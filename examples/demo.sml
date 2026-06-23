(* examples/demo.sml — sml-fol demonstration *)

val () =
let
  val line = String.implode (List.tabulate (60, fn _ => #"-"))
  fun section s = print (line ^ "\n" ^ s ^ "\n" ^ line ^ "\n")
  fun pr s = print (s ^ "\n")

  fun resultStr Fol.Valid   = "Valid"
    | resultStr Fol.Refuted = "Refuted"
    | resultStr Fol.Unknown = "Unknown"
in

  (* ------------------------------------------------------------------ *)
  section "1. Parsing and pretty-printing"
  ; let val formulas =
          [ "P(a) | ~P(a)"
          , "all x. ex y. R(x,y)"
          , "(P(x) -> Q(x)) -> (~Q(x) -> ~P(x))"
          , "all x. all y. x = y -> y = x"
          ]
    in  List.app (fn s =>
          let val f = Fol.parse s
              val pp = Fol.pretty f
          in  pr ("  parse/pretty: " ^ s); pr ("    -> " ^ pp) end)
          formulas
    end

  (* ------------------------------------------------------------------ *)
  ; section "2. Free variables"
  ; let val examples =
          [ "P(x,y)"
          , "all x. P(x,y)"
          , "ex y. P(x,y)"
          , "all x. all y. R(x,y)"
          ]
    in  List.app (fn s =>
          pr ("  freeVars(" ^ s ^ ") = [" ^
              String.concatWith "," (Fol.freeVars (Fol.parse s)) ^ "]"))
          examples
    end

  (* ------------------------------------------------------------------ *)
  ; section "3. NNF and prenex normal form"
  ; let val examples =
          [ "~(P(x) & Q(x))"
          , "~(all x. P(x))"
          , "P(x) -> Q(x)"
          , "(all x. P(x)) & Q(b)"
          ]
    in  List.app (fn s =>
          let val f = Fol.parse s
          in  pr ("  NNF    of [" ^ s ^ "]: " ^ Fol.pretty (Fol.toNNF f))
            ; pr ("  Prenex of [" ^ s ^ "]: " ^ Fol.pretty (Fol.toPrenex f))
          end)
          examples
    end

  (* ------------------------------------------------------------------ *)
  ; section "4. Skolemization"
  ; let val examples =
          [ "ex x. P(x)"
          , "all x. ex y. R(x,y)"
          , "ex x. ex y. R(x,y)"
          , "all x. all y. ex z. R(x,y,z)"
          ]
    in  List.app (fn s =>
          pr ("  skolemize [" ^ s ^ "]: " ^ Fol.pretty (Fol.skolemize (Fol.parse s))))
          examples
    end

  (* ------------------------------------------------------------------ *)
  ; section "5. isValid: tautologies and non-theorems"
  ; let val examples =
          [ ("P(a) | ~P(a)",                          "law of excluded middle")
          , ("P(a) & ~P(a)",                          "contradiction")
          , ("(P(a) -> Q(a)) -> (~Q(a) -> ~P(a))",   "contraposition")
          , ("(all x. P(x)) -> P(a)",                 "all-elim")
          , ("P(a) -> (ex x. P(x))",                  "ex-intro")
          , ("ex x. (D(x) -> (all y. D(y)))",         "Drinker paradox")
          , ("(all y. (ex x. R(x,y))) -> (ex x. (all y. R(x,y)))", "all-ex NOT ex-all")
          ]
    in  List.app (fn (s, name) =>
          let val r = Fol.isValid (Fol.parse s)
          in  pr ("  " ^ resultStr r ^ " [" ^ name ^ "]: " ^ s) end)
          examples
    end

  (* ------------------------------------------------------------------ *)
  ; section "6. Tableaux prover detail: Drinker paradox"
  ; let val f = Fol.parse "ex x. (D(x) -> (all y. D(y)))"
    in  pr ("  Formula : " ^ Fol.pretty f)
      ; pr ("  Tableaux: " ^ resultStr (Fol.tableaux 5000 f))
      ; pr ("  Resolut.: " ^ resultStr (Fol.resolution 5000 f))
    end

  (* ------------------------------------------------------------------ *)
  ; section "Done."

end
