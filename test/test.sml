(*  test.sml — comprehensive test suite for sml-fol
    Written BEFORE the implementation (TDD).

    Covers:
      1. Term parsing and pretty-printing (round-trip)
      2. Formula parsing and pretty-printing (round-trip)
      3. Free-variable extraction
      4. Capture-avoiding substitution
      5. NNF transformation
      6. Prenex normal form
      7. Skolemization vectors (reference)
      8. CNF conversion
      9. Tableau prover — propositional core (valid / refuted)
     10. Tableau prover — first-order corpus (valid / unknown cap)
     11. Resolution prover — propositional core
     12. Resolution prover — first-order corpus
     13. AGREEMENT: both engines agree on the validity corpus
     14. Classic philosophical / logic corpora
*)

structure Tests =
struct
  open Harness

  (* ------------------------------------------------------------------ helpers *)
  fun sortStrings xs = ListMergeSort.sort (fn (a,b) => String.compare(a,b) = GREATER) xs

  fun resultToString Fol.Valid   = "Valid"
    | resultToString Fol.Refuted = "Refuted"
    | resultToString Fol.Unknown = "Unknown"

  fun checkResult name expected actual =
    checkString name (resultToString expected, resultToString actual)

  (* parse shorthand *)
  val pf = Fol.parse
  val pt = Fol.parseTerm

  (* ------------------------------------------------------------------ 1. Term round-trip *)
  fun testTermRoundTrip () =
  ( section "Term round-trip"
  ; check "variable x"        (Fol.prettyTerm (pt "x")          = "x")
  ; check "constant a"        (Fol.prettyTerm (pt "a")          = "a")
  ; check "f(x)"              (Fol.prettyTerm (pt "f(x)")        = "f(x)")
  ; check "f(x,y)"            (Fol.prettyTerm (pt "f(x,y)")      = "f(x,y)")
  ; check "g(f(x),y)"         (Fol.prettyTerm (pt "g(f(x),y)")  = "g(f(x),y)")
  ; check "constant zero"     (Fol.prettyTerm (pt "zero")        = "zero")
  )

  (* ------------------------------------------------------------------ 2. Formula round-trip *)
  fun testFormRoundTrip () =
  ( section "Formula round-trip"
  ; check "top"               (Fol.pretty (pf "true")           = "true")
  ; check "bot"               (Fol.pretty (pf "false")          = "false")
  ; check "pred P(x)"        (Fol.pretty (pf "P(x)")           = "P(x)")
  ; check "eq t=s"            (Fol.pretty (pf "x = y")          = "x = y")
  ; check "negation"          (Fol.pretty (pf "~P(x)")          = "~P(x)")
  ; check "and"               (Fol.pretty (pf "P(x) & Q(y)")    = "P(x) & Q(y)")
  ; check "or"                (Fol.pretty (pf "P(x) | Q(y)")    = "P(x) | Q(y)")
  ; check "imp"               (Fol.pretty (pf "P(x) -> Q(y)")   = "P(x) -> Q(y)")
  ; check "iff"               (Fol.pretty (pf "P(x) <-> Q(y)")  = "P(x) <-> Q(y)")
  ; check "all"               (Fol.pretty (pf "all x. P(x)")    = "all x. P(x)")
  ; check "ex"                (Fol.pretty (pf "ex x. P(x)")     = "ex x. P(x)")
  ; check "nested quant"      (Fol.pretty (pf "all x. ex y. R(x,y)") = "all x. ex y. R(x,y)")
  )

  (* ------------------------------------------------------------------ 3. Free variables *)
  fun testFreeVars () =
  ( section "Free variables"
  ; checkStringList "P(x,y)" (["x","y"], Fol.freeVars (pf "P(x,y)"))
  ; checkStringList "all x. P(x,y)" (["y"], Fol.freeVars (pf "all x. P(x,y)"))
  ; checkStringList "ex y. P(x,y)" (["x"], Fol.freeVars (pf "ex y. P(x,y)"))
  ; checkStringList "closed" ([], Fol.freeVars (pf "all x. all y. R(x,y)"))
  ; checkStringList "top has none" ([], Fol.freeVars (pf "true"))
  )

  (* ------------------------------------------------------------------ 4. Capture-avoiding substitution *)
  fun testSubst () =
  ( section "Capture-avoiding substitution"
  (* substituting x->a in P(x) gives P(a) *)
  ; check "simple subst"
      (Fol.pretty (Fol.substForm "x" (pt "a") (pf "P(x)")) = "P(a)")
  (* substituting x->y in (all y. P(x,y)) must rename bound y *)
  ; let val result = Fol.substForm "x" (pt "y") (pf "all y. P(x,y)")
        val s = Fol.pretty result
    in  check "capture-avoid all" (s <> "all y. P(y,y)") end
  (* substituting x->f(x) in (all x. Q(x)) — x is bound, no effect *)
  ; check "bound not substituted"
      (Fol.pretty (Fol.substForm "x" (pt "f(x)") (pf "all x. Q(x)"))
       = "all x. Q(x)")
  (* nested: substitute x->a in (all y. ex x. R(y,x)) — x bound, no effect *)
  ; check "nested bound safe"
      (Fol.pretty (Fol.substForm "x" (pt "a") (pf "all y. ex x. R(y,x)"))
       = "all y. ex x. R(y,x)")
  )

  (* ------------------------------------------------------------------ 5. NNF *)
  fun testNNF () =
  ( section "NNF"
  ; check "atom unchanged"    (Fol.pretty (Fol.toNNF (pf "P(x)")) = "P(x)")
  ; check "neg atom"          (Fol.pretty (Fol.toNNF (pf "~P(x)")) = "~P(x)")
  ; check "double neg"        (Fol.pretty (Fol.toNNF (pf "~~P(x)")) = "P(x)")
  ; check "neg-and to or"     (Fol.pretty (Fol.toNNF (pf "~(P(x) & Q(x))"))
                               = "~P(x) | ~Q(x)")
  ; check "neg-or to and"     (Fol.pretty (Fol.toNNF (pf "~(P(x) | Q(x))"))
                               = "~P(x) & ~Q(x)")
  ; check "imp to or"         (Fol.pretty (Fol.toNNF (pf "P(x) -> Q(x)"))
                               = "~P(x) | Q(x)")
  ; check "neg-all to ex"     (Fol.pretty (Fol.toNNF (pf "~(all x. P(x))"))
                               = "ex x. ~P(x)")
  ; check "neg-ex to all"     (Fol.pretty (Fol.toNNF (pf "~(ex x. P(x))"))
                               = "all x. ~P(x)")
  )

  (* ------------------------------------------------------------------ 6. Prenex *)
  fun testPrenex () =
  ( section "Prenex normal form"
  (* purely propositional — no quantifiers added *)
  ; check "prop prenex trivial"
      (let val f = Fol.toPrenex (pf "P(a) & Q(b)")
           val s = Fol.pretty f
       in s = "P(a) & Q(b)" end)
  (* single quantifier already prenex *)
  ; check "already prenex"
      (Fol.pretty (Fol.toPrenex (pf "all x. P(x)")) = "all x. P(x)")
  (* quantifier should move to front *)
  ; check "pull-all out of and"
      (let val f   = Fol.toPrenex (pf "(all x. P(x)) & Q(a)")
           val s   = Fol.pretty f
       in  String.isPrefix "all " s end)
  )

  (* ------------------------------------------------------------------ 7. Skolemization reference vectors *)
  fun testSkolem () =
  ( section "Skolemization"
  (* all x. P(x) → all x. P(x)  (no existential to remove) *)
  ; let val f = Fol.skolemize (pf "all x. P(x)")
    in  check "all-only unchanged" (Fol.pretty f = "all x. P(x)") end
  (* ex x. P(x) → P(_sk0)  (Skolem constant) *)
  ; let val s = Fol.pretty (Fol.skolemize (pf "ex x. P(x)"))
    in  check "ex-only becomes constant" (s = "P(_sk0)") end
  (* all x. ex y. R(x,y) → all x. R(x, _sk0(x))  (Skolem function) *)
  ; let val s = Fol.pretty (Fol.skolemize (pf "all x. ex y. R(x,y)"))
    in  check "exists under all becomes skolem fn"
              (s = "all x. R(x,_sk0(x))") end
  (* ex x. ex y. R(x,y) → R(_sk0, _sk1)  (two Skolem constants) *)
  ; let val s = Fol.pretty (Fol.skolemize (pf "ex x. ex y. R(x,y)"))
    in  check "two ex becomes two constants"
              (s = "R(_sk0,_sk1)") end
  )

  (* ------------------------------------------------------------------ 8. CNF *)
  fun testCNF () =
  ( section "CNF of QF formulas"
  ; let val clauses = Fol.toCNF (pf "P(a)")
    in  checkInt "unit clause" (1, length clauses) end
  ; let val clauses = Fol.toCNF (pf "P(a) & Q(b)")
    in  checkInt "two unit clauses" (2, length clauses) end
  ; let val clauses = Fol.toCNF (pf "P(a) | Q(b)")
    in  checkInt "one binary clause" (1, length clauses)
      ; checkInt "clause has 2 lits" (2, length (hd clauses)) end
  ; let val clauses = Fol.toCNF (pf "(P(a) | Q(b)) & (R(c) | S(d))")
    in  checkInt "two binary clauses" (2, length clauses) end
  )

  (* ------------------------------------------------------------------ 9. Tableau — propositional *)
  fun testTableauxProp () =
  ( section "Tableau: propositional core"
  ; checkResult "taut P|~P"    Fol.Valid   (Fol.tableaux 1000 (pf "P(a) | ~P(a)"))
  ; checkResult "taut P->P"    Fol.Valid   (Fol.tableaux 1000 (pf "P(a) -> P(a)"))
  ; checkResult "taut (P->Q)->(~Q->~P)" Fol.Valid
        (Fol.tableaux 1000 (pf "(P(a) -> Q(a)) -> (~Q(a) -> ~P(a))"))
  ; checkResult "refuted P&~P" Fol.Refuted (Fol.tableaux 1000 (pf "P(a) & ~P(a)"))
  ; checkResult "refuted false" Fol.Refuted (Fol.tableaux 1000 (pf "false"))
  ; checkResult "valid true"   Fol.Valid   (Fol.tableaux 1000 (pf "true"))
  )

  (* ------------------------------------------------------------------ 10. Tableau — FOL *)
  fun testTableauxFOL () =
  ( section "Tableau: first-order"
  (* ∀x. P(x) → P(a) *)
  ; checkResult "all-elim"     Fol.Valid
        (Fol.tableaux 2000 (pf "(all x. P(x)) -> P(a)"))
  (* P(a) → ∃x. P(x) *)
  ; checkResult "ex-intro"     Fol.Valid
        (Fol.tableaux 2000 (pf "P(a) -> (ex x. P(x))"))
  (* ∀x. (P(x) → Q(x)), ∀x. P(x) → ∀x. Q(x) *)
  ; checkResult "barbara"      Fol.Valid
        (Fol.tableaux 2000
           (pf "(all x. (P(x) -> Q(x))) -> ((all x. P(x)) -> (all x. Q(x)))"))
  (* equality reflexivity: ∀x. x=x *)
  ; checkResult "eq-refl"      Fol.Valid
        (Fol.tableaux 2000 (pf "all x. x = x"))
  (* drinker paradox: ∃x. D(x) → ∀y. D(y) *)
  ; checkResult "drinker"      Fol.Valid
        (Fol.tableaux 5000
           (pf "ex x. (D(x) -> (all y. D(y)))"))
  (* ∃x.∀y. P(x,y) → ∀y.∃x. P(x,y) *)
  ; checkResult "ex-all to all-ex" Fol.Valid
        (Fol.tableaux 5000
           (pf "(ex x. (all y. R(x,y))) -> (all y. (ex x. R(x,y)))"))
  (* This direction does NOT hold *)
  ; checkResult "all-ex NOT ex-all" Fol.Refuted
        (Fol.tableaux 5000
           (pf "(all y. (ex x. R(x,y))) -> (ex x. (all y. R(x,y)))"))
  )

  (* ------------------------------------------------------------------ 11. Resolution — propositional *)
  fun testResolutionProp () =
  ( section "Resolution: propositional core"
  ; checkResult "taut P|~P"    Fol.Valid   (Fol.resolution 1000 (pf "P(a) | ~P(a)"))
  ; checkResult "taut P->P"    Fol.Valid   (Fol.resolution 1000 (pf "P(a) -> P(a)"))
  ; checkResult "taut contrapos" Fol.Valid
        (Fol.resolution 1000 (pf "(P(a) -> Q(a)) -> (~Q(a) -> ~P(a))"))
  ; checkResult "refuted P&~P" Fol.Refuted (Fol.resolution 1000 (pf "P(a) & ~P(a)"))
  ; checkResult "refuted false" Fol.Refuted (Fol.resolution 1000 (pf "false"))
  ; checkResult "valid true"   Fol.Valid   (Fol.resolution 1000 (pf "true"))
  )

  (* ------------------------------------------------------------------ 12. Resolution — FOL *)
  fun testResolutionFOL () =
  ( section "Resolution: first-order"
  ; checkResult "all-elim"     Fol.Valid
        (Fol.resolution 2000 (pf "(all x. P(x)) -> P(a)"))
  ; checkResult "ex-intro"     Fol.Valid
        (Fol.resolution 2000 (pf "P(a) -> (ex x. P(x))"))
  ; checkResult "barbara"      Fol.Valid
        (Fol.resolution 2000
           (pf "(all x. (P(x) -> Q(x))) -> ((all x. P(x)) -> (all x. Q(x)))"))
  ; checkResult "eq-refl"      Fol.Valid
        (Fol.resolution 2000 (pf "all x. x = x"))
  ; checkResult "drinker"      Fol.Valid
        (Fol.resolution 5000
           (pf "ex x. (D(x) -> (all y. D(y)))"))
  ; checkResult "ex-all to all-ex" Fol.Valid
        (Fol.resolution 5000
           (pf "(ex x. (all y. R(x,y))) -> (all y. (ex x. R(x,y)))"))
  )

  (* ------------------------------------------------------------------ 13. Agreement corpus *)
  fun testAgreement () =
  ( section "Engine agreement (tableaux == resolution)"
  ; let
      val corpus =
        [ "P(a) | ~P(a)"
        , "P(a) -> P(a)"
        , "(P(a) -> Q(a)) -> (~Q(a) -> ~P(a))"
        , "P(a) & ~P(a)"
        , "(all x. P(x)) -> P(a)"
        , "P(a) -> (ex x. P(x))"
        , "(all x. (P(x) -> Q(x))) -> ((all x. P(x)) -> (all x. Q(x)))"
        , "all x. x = x"
        , "ex x. (D(x) -> (all y. D(y)))"
        , "(ex x. (all y. R(x,y))) -> (all y. (ex x. R(x,y)))"
        ]
      val cap = 5000
      fun check1 s =
        let val f = pf s
            val rt = Fol.tableaux   cap f
            val rr = Fol.resolution cap f
        in  case (rt, rr) of
              (Fol.Unknown, _) => check ("agree: " ^ s) true  (* both may be Unknown *)
            | (_, Fol.Unknown) => check ("agree: " ^ s) true
            | _ => checkResult ("agree: " ^ s) rt rr
        end
    in
      List.app check1 corpus
    end
  )

  (* ------------------------------------------------------------------ 14. isValid convenience *)
  fun testIsValid () =
  ( section "isValid convenience wrapper"
  ; checkResult "tautology"    Fol.Valid   (Fol.isValid (pf "P(a) | ~P(a)"))
  ; checkResult "contradiction" Fol.Refuted (Fol.isValid (pf "P(a) & ~P(a)"))
  ; checkResult "barbara valid" Fol.Valid
        (Fol.isValid
           (pf "(all x. (P(x) -> Q(x))) -> ((all x. P(x)) -> (all x. Q(x)))"))
  )

  (* ------------------------------------------------------------------ regressions *)

  (* both engines give `expected`; `cap` steps each *)
  fun checkBoth cap expected s =
    ( checkResult ("tableaux: " ^ s) expected (Fol.tableaux cap (pf s))
    ; checkResult ("resolution: " ^ s) expected (Fol.resolution cap (pf s)) )

  fun testClauseSimplify () =
  ( section "True and false literals in clauses"
  ; checkBoth 1000 Fol.Refuted "true & P(A)"
  ; checkBoth 1000 Fol.Refuted "ex x. ex y. (x = y & P(x))"
  ; checkBoth 1000 Fol.Refuted "~(false | ~P(A))"
  ; checkBoth 1000 Fol.Valid   "(false | P(A)) -> P(A)"
  ; checkBoth 1000 Fol.Refuted "(A = A | P(A)) -> P(A)"
  )

  fun testRenameApart () =
  ( section "Bound variables renamed apart"
  ; checkBoth 5000 Fol.Refuted
      "(ex x. P(x)) & (ex x. Q(x)) -> (ex x. (P(x) & Q(x)))"
  ; checkBoth 5000 Fol.Valid
      "(ex x. (P(x) & Q(x))) -> (ex x. P(x)) & (ex x. Q(x))"
  ; checkString "prenex keeps a free variable free"
      ("all x'. P(x) & R(x')",
       Fol.pretty (Fol.toPrenex (pf "P(x) & (all x. R(x))")))
  ; checkString "prenex, quantifiers under a connective"
      ("all x. all x'. all x''. P(x) & (Q(x') & R(x''))",
       Fol.pretty (Fol.toPrenex
         (pf "(all x. P(x)) & ((all x. Q(x)) & (all x. R(x)))")))
  ; checkString "prenex, new name avoids the names in use"
      ("all x''. P(x) & R(x'',x')",
       Fol.pretty (Fol.toPrenex (pf "P(x) & (all x. R(x,x'))")))
  ; checkStringList "free in one part, bound in another"
      (["x"], Fol.freeVars (pf "(all x. P(x)) & Q(x)"))
  ; checkStringList "free in one part, bound in another (ex)"
      (["x", "y"], Fol.freeVars (pf "(ex y. P(y)) -> R(x,y)"))
  )

  fun testUnifier () =
  ( section "Unifier of argument lists"
  ; checkBoth 1000 Fol.Refuted
      "((all x. (P(x,x) -> Q(x))) & (all y. P(y,A))) -> Q(B)"
  ; checkBoth 1000 Fol.Valid
      "((all x. (P(x,x) -> Q(x))) & (all y. P(y,A))) -> Q(A)"
  )

  fun testFreeVarGoals () =
  ( section "Free variables are universal"
  ; checkBoth 1000 Fol.Refuted "P(x) -> P(y)"
  ; checkBoth 1000 Fol.Refuted "P(a) -> P(b)"
  ; checkBoth 1000 Fol.Refuted "x = y"
  ; checkBoth 1000 Fol.Valid   "(all x. P(x)) -> P(y)"
  ; checkBoth 1000 Fol.Refuted "(all x. P(x)) | ~P(x)"
  )

  fun testEquality () =
  ( section "Equality"
  ; List.app (checkBoth 1000 Fol.Valid)
      [ "A = B -> B = A"
      , "A = B & B = C -> A = C"
      , "(A = B & P(A)) -> P(B)"
      , "A = B -> F(A,C) = F(B,C)"
      , "all x. all y. (x = y -> y = x)"
      , "(all x. F(x) = x) -> F(F(A)) = A"
      , "F(F(F(A))) = A & F(F(F(F(F(A))))) = A -> F(A) = A"
      , "(all x. all y. x = y) -> (P(A) -> P(B))" ]
  ; List.app (checkBoth 1000 Fol.Refuted)
      [ "A = B"
      , "A = B -> P(A)"
      , "F(A) = F(B) -> A = B"
      , "(P(A) & P(B)) -> A = B" ]
  )

  fun testSaturation () =
  ( section "Resolution saturates"
  ; checkBoth Fol.defaultCap Fol.Refuted "(all x. (P(x) -> Q(x))) -> (all x. Q(x))"
  ; checkBoth Fol.defaultCap Fol.Refuted "(P <-> Q) <-> (~P -> Q)"
  ; checkBoth Fol.defaultCap Fol.Valid   "(P <-> Q) <-> (Q <-> P)"
  ; checkResult "isValid of a non-theorem" Fol.Refuted
      (Fol.isValid (pf "(all x. (P(x) -> Q(x))) -> (all x. Q(x))"))
  (* self-resolution squares the size of the terms here *)
  ; List.app (fn s =>
      checkResult ("large terms: " ^ s) Fol.Unknown (Fol.resolution 1500 (pf s)))
      [ "((all y. R(v,B)) -> u = u) <-> (ex z. ex x. R(z,F(x)))"
      , "~((ex z. P(z)) <-> ~(ex y. ex x. R(x,F(y))))" ]
  ; checkResult "resolution stops at its cap" Fol.Unknown
      (Fol.resolution 100 (pf "(all x. (P(x) -> P(F(x)))) & P(A) -> P(B)"))
  )

  fun testInstances () =
  ( section "Tableau instances"
  ; checkBoth 2000 Fol.Valid "(all x. P(x)) -> P(F(A))"
  ; checkBoth 2000 Fol.Valid "(all x. (P(x) -> P(F(x)))) & P(A) -> P(F(F(F(A))))"
  ; checkBoth 5000 Fol.Valid
      "(all x. (P(x) -> (all y. Q(y)))) -> (P(A) -> Q(B))"
  )

  fun testCap () =
  let
    (* P0 | Q0, P1 | Q1, ... -> R: every branch stays open until the last *)
    fun conj g n = String.concatWith " & " (List.tabulate (n, g))
    fun i2s i = Int.toString i
    fun wideOf n = conj (fn i => "(P" ^ i2s i ^ " | Q" ^ i2s i ^ ")") n
               ^ " & ~R & R0 & (R0 -> R) -> false"
    val wide = wideOf 8
    (* a strict order without a last element: every counter-model is infinite *)
    val order = "~((all x. ~R(x,x)) & (all x. ex y. R(x,y)) & "
                ^ "(all x. all y. all z. (R(x,y) & R(y,z) -> R(x,z))))"
  in
    section "Tableau step cap"
  ; checkResult "cap bounds all branches together" Fol.Unknown
      (Fol.tableaux 100 (pf (wideOf 16)))
  ; checkResult "a small cap still proves it" Fol.Valid (Fol.tableaux 100 (pf wide))
  ; checkResult "same with a larger cap" Fol.Valid (Fol.tableaux 10000 (pf wide))
  ; checkResult "no finite counter-model -> Unknown" Fol.Unknown
      (Fol.tableaux 2000 (pf order))
  ; checkResult "negative cap" Fol.Unknown (Fol.tableaux ~1 (pf "true"))
  ; checkResult "negative cap, resolution" Fol.Unknown (Fol.resolution ~1 (pf "P -> P"))
  ; checkBoth 0 Fol.Valid "true"
  (* resolution's cap once counted rounds, tableaux' the length of a branch *)
  ; checkBoth 3 Fol.Valid "((P -> Q) -> P) -> P"
  ; checkBoth 5 Fol.Valid
      "(all x. (P(x) -> Q(x))) & (all x. (Q(x) -> R(x))) -> (all x. (P(x) -> R(x)))"
  ; checkBoth 20 Fol.Valid "ex x. all y. all z. ((P(y) -> Q(z)) -> (P(x) -> Q(x)))"
  ; checkBoth 1 Fol.Refuted "(all x. ex y. R(x,y)) -> (ex y. all x. R(x,y))"
  end

  fun testFreshNames () =
  ( section "Generated names avoid the input's"
  ; checkBoth 1000 Fol.Refuted "~P(_sk0) -> ((ex x. P(x)) -> P(_sko0))"
  ; checkBoth 1000 Fol.Refuted "(ex x. P(x)) -> P(_sk0)"
  ; checkBoth 1000 Fol.Refuted "(ex x. P(x)) -> P(_sko0)"
  ; checkString "skolemize skips _sk0"
      ("P(_sk1) & Q(_sk0)", Fol.pretty (Fol.skolemize (pf "(ex x. P(x)) & Q(_sk0)")))
  )

  fun testLowerCaseConstants () =
  let fun roundTrip s = Fol.parse (Fol.pretty (pf s)) = pf s in
    section "Lower-case constants and trailing input"
  ; checkString "c() prints with parentheses" ("P(c())", Fol.pretty (pf "P(c())"))
  ; checkString "upper-case constant prints bare" ("P(C)", Fol.pretty (pf "P(C())"))
  ; check "P(c()) round-trips" (roundTrip "P(c())")
  ; check "f(c(),x) = c() round-trips" (roundTrip "f(c(),x) = c()")
  ; check "c() = c() has equal sides"
      (case pf "c() = c()" of Fol.Eq (s, t) => Rewrite.termEq s t | _ => false)
  ; List.app (fn s =>
      check ("parseTerm rejects " ^ s)
        ((ignore (pt s); false) handle Fol.Parse _ => true))
      ["F(A))", "x = y = z", "x y", ""]
  ; checkString "parseTerm allows trailing blanks" ("F(A)", Fol.prettyTerm (pt "F(A)  "))
  end

  (* ------------------------------------------------------------------ main runner *)
  fun runAll () =
  ( testTermRoundTrip ()
  ; testFormRoundTrip ()
  ; testFreeVars ()
  ; testSubst ()
  ; testNNF ()
  ; testPrenex ()
  ; testSkolem ()
  ; testCNF ()
  ; testTableauxProp ()
  ; testTableauxFOL ()
  ; testResolutionProp ()
  ; testResolutionFOL ()
  ; testAgreement ()
  ; testIsValid ()
  ; testClauseSimplify ()
  ; testRenameApart ()
  ; testUnifier ()
  ; testFreeVarGoals ()
  ; testEquality ()
  ; testInstances ()
  ; testCap ()
  ; testFreshNames ()
  ; testLowerCaseConstants ()
  ; testSaturation ()
  ; Harness.run ()
  )

  val run = runAll
end
