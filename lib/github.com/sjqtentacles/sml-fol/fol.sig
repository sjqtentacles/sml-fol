(* fol.sig

   First-order logic (FOL) in pure Standard ML: a parser, pretty-printer,
   capture-avoiding substitution, and two independent validity provers that
   must agree — analytic free-variable tableaux and resolution refutation.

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
   naming scheme (`_sk0`, `_sk1`, …) derived only from structural position.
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
       f(t,...)  (function applications, upper-case or arbitrary with cap)
       a, b      (constants = 0-ary applications; upper-case or declared)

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
  (* Both provers are bounded and may time-out on the cap. *)
  datatype result = Valid | Refuted | Unknown

  (* ------------------------------------------------------------------ tableau prover *)
  (* Free-variable analytic tableaux with unification closure.
     `tableaux maxSteps form` returns Valid if a closed tableau is found within
     maxSteps steps, Refuted if a counter-model is found (propositional core),
     Unknown if the cap is hit.
     For purely propositional inputs, Refuted is exact (never Unknown). *)
  val tableaux   : int -> form -> result

  (* ------------------------------------------------------------------ resolution prover *)
  (* Resolution refutation: NNF -> prenex -> Skolemize -> CNF clauses ->
     binary resolution + factoring.
     Returns Valid (refutation found) / Refuted (model found) / Unknown (cap). *)
  val resolution : int -> form -> result

  (* ------------------------------------------------------------------ combined interface *)
  (* Default step cap (used by the convenience wrappers). *)
  val defaultCap : int

  (* `isValid f` runs both engines with defaultCap and returns Valid if both
     agree, Refuted if both agree, Unknown if either returns Unknown or they
     disagree (should not happen on well-behaved inputs — disagreement raises
     in test mode). *)
  val isValid : form -> result

  (* ------------------------------------------------------------------ Skolemization *)
  (* Convert a formula to Skolem normal form (prenex universal + Skolem fns).
     Returned formula is equisatisfiable, not logically equivalent. *)
  val skolemize : form -> form

  (* NNF (negations pushed to atoms) *)
  val toNNF     : form -> form

  (* Prenex normal form (all quantifiers out front) *)
  val toPrenex  : form -> form

  (* CNF of a quantifier-free formula as a list of clauses (list of literals).
     A literal is a form (Pred/Eq/Not(Pred)/Not(Eq)/Top/Bot).
     Raises if the formula contains quantifiers. *)
  val toCNF     : form -> form list list
end
