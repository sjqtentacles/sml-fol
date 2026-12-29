(* fol.sig

   First-order logic (FOL) in pure Standard ML: a parser, pretty-printer,
   capture-avoiding substitution, and two independent validity provers
   that must not contradict each other — analytic tableaux and resolution
   refutation, both with equality.

   Terms are the same shape as Rewrite.term (variables are lower-case-initial
   or listed explicitly; function/constant symbols are capitalized or declared
   as constants), reusing the vendored sml-rewrite library for most-general
   unification (with occurs-check) and substitution.

   Formulas are built from atomic predicates and equality, connected with the
   standard propositional connectives, and closed with universal and
   existential quantifiers.

   DETERMINISM
   -----------
   No FFI, threads, wall-clock, or external RNG.  Skolem symbols use a fixed
   naming scheme (`_sk0`, `_sk1`, …) derived only from structural position,
   skipping names that the formula already uses.
   Tableau branch ordering and resolution clause ordering are both fixed and
   deterministic, so the same inputs always produce the same outputs under
   MLton and Poly/ML.

   DECIDABILITY / TERMINATION
   --------------------------
   FOL validity is undecidable in general.  Both provers are bounded: they
   accept an explicit step cap and return `Unknown` when the cap is exhausted.
   On the validity corpus included in the test suite both engines terminate
   well within the default cap.

   CONCRETE SYNTAX
   ---------------
   Terms:
       x, y, z   (lower-case-initial → variables)
       f(t,...)  (function applications, upper-case or lower-case)
       A, c()    (constants = 0-ary applications: a bare upper-case name, or
                  any name followed by "()")

   Formulas (loosest to tightest binding):
       <->        biconditional (IFF)    right-associative
       ->         implication   (IMP)    right-associative
       |          disjunction   (OR)     left-associative
       &          conjunction   (AND)    left-associative
       ~          negation               prefix
       all x. F   universal quantifier
       ex  x. F   existential quantifier
       p(t,...)   predicate application
       t = t      equality
       true / false   constants
       ( F )      grouping

   `pretty` round-trips: `parse (pretty f)` yields an alpha-equivalent formula.
*)

signature FOL =
sig
  (* ------------------------------------------------------------------ terms *)
  (* Reuse the term type from the vendored sml-rewrite library verbatim.
     Variables are Var of string; constants/functions are App of string * term list. *)
  type term = Rewrite.term

  (* ------------------------------------------------------------------ formulas *)
  datatype form =
      Pred of string * term list      (* predicate applied to terms *)
    | Eq   of term  * term            (* t1 = t2 *)
    | Not  of form
    | And  of form  * form
    | Or   of form  * form
    | Imp  of form  * form
    | Iff  of form  * form
    | All  of string * form           (* ∀x. φ *)
    | Ex   of string * form           (* ∃x. φ *)
    | Top                             (* truth *)
    | Bot                             (* falsity *)

  exception Parse of string

  (* ------------------------------------------------------------------ parsing / printing *)
  val parse      : string -> form
  (* Both raise Parse on malformed input, including trailing input. *)
  val parseTerm  : string -> term

  (* pretty-prints a formula in the concrete syntax above *)
  val pretty     : form -> string
  val prettyTerm : term -> string

  (* sorted, de-duplicated free variable names in a formula *)
  val freeVars   : form -> string list

  (* ------------------------------------------------------------------ substitution *)
  (* Capture-avoiding substitution of a term for a free variable in a formula.
     Bound variables are renamed as needed (using a fixed primed scheme). *)
  val substForm  : string -> term -> form -> form

  (* ------------------------------------------------------------------ result type *)
  (* Both provers are bounded and may time-out on the cap. A maxSteps from 0 to
     defaultCap allows defaultCap steps, a larger one that many, a negative one
     none (the answer is then Unknown). *)
  datatype result = Valid | Refuted | Unknown

  (* ------------------------------------------------------------------ tableau prover *)
  (* In both provers a free variable stands for an arbitrary individual (the
     universal closure of the formula is what is proved), the domain is not
     empty, and `=` is true equality. *)

  (* Analytic tableaux: universals are instantiated with the ground terms of
     their branch, and branches are closed modulo their equations.
     `tableaux maxSteps form` returns Valid if a closed tableau is found within
     the step cap (counted over all branches), Refuted if a finite
     counter-model is found, Unknown if the cap is hit first. Where the cap is
     hit a second pass, with the same cap, looks for a counter-model by
     using existing terms as witnesses. *)
  val tableaux   : int -> form -> result

  (* ------------------------------------------------------------------ resolution prover *)
  (* Resolution refutation: NNF -> prenex -> Skolemize -> CNF clauses ->
     binary resolution + factoring + paramodulation + equality resolution.
     Returns Valid (refutation found) / Refuted (saturated without one) /
     Unknown (cap, or saturated only up to a bound on clause size). Every
     initial clause and every inference is one step, a large one more. *)
  val resolution : int -> form -> result

  (* ------------------------------------------------------------------ combined interface *)
  (* Default step cap (used by the convenience wrappers). *)
  val defaultCap : int

  (* `isValid f` runs both engines with defaultCap and returns the answer they
     agree on, or the answer of one if the other returns Unknown. Unknown if
     both do, or if they disagree (should not happen). *)
  val isValid : form -> result

  (* ------------------------------------------------------------------ Skolemization *)
  (* Convert a formula to Skolem normal form (prenex universal + Skolem fns).
     Returned formula is equisatisfiable, not logically equivalent. *)
  val skolemize : form -> form

  (* NNF (negations pushed to atoms) *)
  val toNNF     : form -> form

  (* Prenex normal form (all quantifiers out front). A bound variable whose name
     is taken by a free variable or an earlier quantifier gets primes. *)
  val toPrenex  : form -> form

  (* CNF of a quantifier-free formula as a list of clauses (list of literals).
     A literal is a form (Pred/Eq/Not(Pred)/Not(Eq)/Top/Bot).
     Raises if the formula contains quantifiers. *)
  val toCNF     : form -> form list list
end
