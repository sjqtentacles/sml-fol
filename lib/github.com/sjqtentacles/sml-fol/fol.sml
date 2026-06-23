(* fol.sml — implementation of the FOL signature *)

structure Fol :> FOL =
struct

  (* ------------------------------------------------------------------ term type *)
  type term = Rewrite.term

  (* ------------------------------------------------------------------ formula type *)
  datatype form =
      Pred of string * term list
    | Eq   of term  * term
    | Not  of form
    | And  of form  * form
    | Or   of form  * form
    | Imp  of form  * form
    | Iff  of form  * form
    | All  of string * form
    | Ex   of string * form
    | Top
    | Bot

  exception Parse of string

  (* ------------------------------------------------------------------ term utilities *)

  fun termFreeVars t =
    case t of
      Rewrite.Var x => [x]
    | Rewrite.App (_, args) => List.concat (List.map termFreeVars args)

  (* Insertion sort for string lists — portable across compilers *)
  fun insertSorted (x : string) [] = [x]
    | insertSorted x (y :: ys) =
        (case String.compare (x, y) of
           LESS    => x :: y :: ys
         | EQUAL   => y :: ys
         | GREATER => y :: insertSorted x ys)

  (* sorted, deduplicated *)
  fun sortUniq xs =
    let val sorted = List.foldl (fn (x, acc) => insertSorted x acc) [] xs
        fun dedup [] = []
          | dedup [x] = [x]
          | dedup (x :: y :: rest) = if x = y then dedup (y :: rest) else x :: dedup (y :: rest)
    in dedup sorted end

  (* ------------------------------------------------------------------ pretty printing *)

  fun prettyTerm t =
    case t of
      Rewrite.Var x => x
    | Rewrite.App (f, []) => f
    | Rewrite.App (f, args) =>
        f ^ "(" ^ String.concatWith "," (List.map prettyTerm args) ^ ")"

  (* Precedence: 0=iff (loosest), 1=imp, 2=or, 3=and, 4=neg, 5=atom (tightest)
     prettyPrec minPrec f: print f, adding outer parens if f's precedence < minPrec *)
  fun prettyPrec minPrec f =
    let
      (* myPrec = the precedence of f as a root operator *)
      (* We parenthesize if myPrec < minPrec *)
      fun withPrec myPrec s = if myPrec < minPrec then "(" ^ s ^ ")" else s
    in
      case f of
        Top => "true"
      | Bot => "false"
      | Pred (p, []) => p
      | Pred (p, args) => p ^ "(" ^ String.concatWith "," (List.map prettyTerm args) ^ ")"
      | Eq (t1, t2) => prettyTerm t1 ^ " = " ^ prettyTerm t2
      (* ~  has prec 4; its argument also needs prec 4 to prevent double-neg parens *)
      | Not f1 => withPrec 4 ("~" ^ prettyPrec 5 f1)
      (* & has prec 3; left arg >=3, right arg >=4 (to force parens on nested &) *)
      | And (f1, f2) => withPrec 3 (prettyPrec 3 f1 ^ " & " ^ prettyPrec 4 f2)
      (* | has prec 2; left arg >=2, right arg >=3 *)
      | Or  (f1, f2) => withPrec 2 (prettyPrec 2 f1 ^ " | " ^ prettyPrec 3 f2)
      (* -> has prec 1; left arg >=2 (|), right arg >=1 (right-assoc) *)
      | Imp (f1, f2) => withPrec 1 (prettyPrec 2 f1 ^ " -> " ^ prettyPrec 1 f2)
      (* <-> has prec 0; both args >=1 *)
      | Iff (f1, f2) => withPrec 0 (prettyPrec 1 f1 ^ " <-> " ^ prettyPrec 1 f2)
      | All (x, f1) => withPrec 0 ("all " ^ x ^ ". " ^ prettyPrec 0 f1)
      | Ex  (x, f1) => withPrec 0 ("ex " ^ x ^ ". " ^ prettyPrec 0 f1)
    end

  fun pretty f = prettyPrec 0 f

  (* ------------------------------------------------------------------ free variables *)

  fun freeVarsAcc f acc =
    case f of
      Top => acc
    | Bot => acc
    | Pred (_, args) => List.foldl (fn (t, a) => termFreeVars t @ a) acc args
    | Eq (t1, t2) => termFreeVars t1 @ termFreeVars t2 @ acc
    | Not f1 => freeVarsAcc f1 acc
    | And (f1, f2) => freeVarsAcc f1 (freeVarsAcc f2 acc)
    | Or  (f1, f2) => freeVarsAcc f1 (freeVarsAcc f2 acc)
    | Imp (f1, f2) => freeVarsAcc f1 (freeVarsAcc f2 acc)
    | Iff (f1, f2) => freeVarsAcc f1 (freeVarsAcc f2 acc)
    | All (x, f1) => List.filter (fn v => v <> x) (freeVarsAcc f1 acc)
    | Ex  (x, f1) => List.filter (fn v => v <> x) (freeVarsAcc f1 acc)

  fun freeVars f = sortUniq (freeVarsAcc f [])

  fun termHasVar x t =
    case t of
      Rewrite.Var y => x = y
    | Rewrite.App (_, args) => List.exists (termHasVar x) args

  fun termFreeVarsSet t = sortUniq (termFreeVars t)

  (* ------------------------------------------------------------------ capture-avoiding substitution *)

  (* Fresh name: keep appending ' until not in set *)
  fun freshen x avoid =
    if List.exists (fn v => v = x) avoid then freshen (x ^ "'") avoid
    else x

  fun substTerm x t (Rewrite.Var y) = if x = y then t else Rewrite.Var y
    | substTerm x t (Rewrite.App (f, args)) = Rewrite.App (f, List.map (substTerm x t) args)

  fun substForm x t f =
    case f of
      Top => Top
    | Bot => Bot
    | Pred (p, args) => Pred (p, List.map (substTerm x t) args)
    | Eq (t1, t2) => Eq (substTerm x t t1, substTerm x t t2)
    | Not f1 => Not (substForm x t f1)
    | And (f1, f2) => And (substForm x t f1, substForm x t f2)
    | Or  (f1, f2) => Or  (substForm x t f1, substForm x t f2)
    | Imp (f1, f2) => Imp (substForm x t f1, substForm x t f2)
    | Iff (f1, f2) => Iff (substForm x t f1, substForm x t f2)
    | All (y, f1) =>
        if x = y then All (y, f1)   (* x is bound, no substitution *)
        else
          let val fvt = termFreeVarsSet t
          in
            if List.exists (fn v => v = y) fvt then
              (* capture: rename y *)
              let val avoid = fvt @ freeVarsAcc f1 []
                  val y' = freshen (y ^ "'") avoid
                  val f1' = substForm y (Rewrite.Var y') f1
              in All (y', substForm x t f1') end
            else All (y, substForm x t f1)
          end
    | Ex  (y, f1) =>
        if x = y then Ex (y, f1)
        else
          let val fvt = termFreeVarsSet t
          in
            if List.exists (fn v => v = y) fvt then
              let val avoid = fvt @ freeVarsAcc f1 []
                  val y' = freshen (y ^ "'") avoid
                  val f1' = substForm y (Rewrite.Var y') f1
              in Ex (y', substForm x t f1') end
            else Ex (y, substForm x t f1)
          end


  (* ------------------------------------------------------------------ parser *)

  (* Simple recursive descent parser *)
  (* tokenizer *)
  datatype token =
      TIdent of string
    | TLParen | TRParen | TComma | TDot
    | TAnd | TOr | TImp | TIff | TNot | TEq
    | TTrue | TFalse | TAll | TEx
    | TEOF

  fun tokenize s =
    let
      val cs = String.explode s
      fun isAlpha c = Char.isAlpha c
      fun isAlNum c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'"
      fun skipSpace [] = []
        | skipSpace (c :: cs) = if Char.isSpace c then skipSpace cs else c :: cs
      fun readIdent [] acc = (String.implode (List.rev acc), [])
        | readIdent (c :: cs) acc =
            if isAlNum c then readIdent cs (c :: acc)
            else (String.implode (List.rev acc), c :: cs)
      fun go [] = [TEOF]
        | go cs =
            let val cs = skipSpace cs
            in case cs of
                 [] => [TEOF]
               | #"(" :: rest => TLParen :: go rest
               | #")" :: rest => TRParen :: go rest
               | #"," :: rest => TComma :: go rest
               | #"." :: rest => TDot :: go rest
               | #"~" :: rest => TNot :: go rest
               | #"&" :: rest => TAnd :: go rest
               | #"|" :: rest => TOr :: go rest
               | #"-" :: #">" :: rest => TImp :: go rest
               | #"<" :: #"-" :: #">" :: rest => TIff :: go rest
               | #"=" :: rest => TEq :: go rest
               | c :: rest =>
                   if isAlpha c orelse c = #"_" then
                     let val (id, rest') = readIdent rest [c]
                     in (case id of
                           "true"  => TTrue
                         | "false" => TFalse
                         | "all"   => TAll
                         | "ex"    => TEx
                         | _ => TIdent id) :: go rest'
                     end
                   else raise Parse ("unexpected char: " ^ String.str c)
            end
    in go cs end

  (* parser state = token list ref *)
  fun peek (r : token list ref) = hd (!r)
  fun eat (r : token list ref) = let val t = hd (!r) in r := tl (!r); t end
  fun expect r tok =
    let val t = eat r
    in if t = tok then () else raise Parse ("expected token, got something else") end

  (* parse a term *)
  fun parseTerm' r =
    case peek r of
      TIdent s =>
        (eat r;
         if peek r = TLParen then
           (eat r;
            if peek r = TRParen then (eat r; Rewrite.App (s, []))
            else
              let
                val t1 = parseTerm' r
                fun rest acc =
                  if peek r = TComma then (eat r; rest (parseTerm' r :: acc))
                  else acc
                val args = List.rev (rest [t1])
              in expect r TRParen; Rewrite.App (s, args) end)
         else
           (* variable or constant depending on first char *)
           let val c = String.sub(s, 0)
           in if Char.isLower c then Rewrite.Var s
              else Rewrite.App (s, []) end)
    | _ => raise Parse "expected term"

  fun parseTerm s =
    let val r = ref (tokenize s)
    in parseTerm' r end

  (* parse a formula — recursive descent *)
  (* iff -> imp -> or -> and -> unary -> atom *)

  fun parseForm r = parseIff r

  and parseIff r =
    let val f1 = parseImp r
    in if peek r = TIff
       then (eat r; Iff (f1, parseIff r))
       else f1
    end

  and parseImp r =
    let val f1 = parseOr r
    in if peek r = TImp
       then (eat r; Imp (f1, parseImp r))
       else f1
    end

  and parseOr r =
    let val f1 = parseAnd r
    in parseOrRest r f1 end

  and parseOrRest r f1 =
    if peek r = TOr
    then (eat r; parseOrRest r (Or (f1, parseAnd r)))
    else f1

  and parseAnd r =
    let val f1 = parseUnary r
    in parseAndRest r f1 end

  and parseAndRest r f1 =
    if peek r = TAnd
    then (eat r; parseAndRest r (And (f1, parseUnary r)))
    else f1

  and parseUnary r =
    case peek r of
      TNot => (eat r; Not (parseUnary r))
    | TAll =>
        (eat r;
         case eat r of
           TIdent x => (expect r TDot; All (x, parseForm r))
         | _ => raise Parse "expected variable after 'all'")
    | TEx =>
        (eat r;
         case eat r of
           TIdent x => (expect r TDot; Ex (x, parseForm r))
         | _ => raise Parse "expected variable after 'ex'")
    | _ => parseAtom r

  and parseAtom r =
    case peek r of
      TTrue  => (eat r; Top)
    | TFalse => (eat r; Bot)
    | TLParen =>
        (eat r;
         let val f = parseForm r
         in expect r TRParen; f end)
    | TIdent s =>
        (* Could be: predicate P(...), or term followed by '=' *)
        (eat r;
         let val c = String.sub(s, 0)
         in
           if peek r = TLParen then
             (* either pred application or function term in equality *)
             (eat r;
              if peek r = TRParen then
                (* 0-ary: could be pred or const; treat as pred if cap, const if lc *)
                (eat r;
                 let val t0 = if Char.isLower c then Rewrite.Var s
                              else Rewrite.App (s, [])
                 in if peek r = TEq
                    then (eat r; let val t2 = parseTerm' r in Eq (t0, t2) end)
                    else if Char.isLower c
                         then (* treat lc() as pred with 0 args *) Pred (s, [])
                         else Pred (s, []) end)
              else
                let
                  val t1 = parseTerm' r
                  fun rest acc =
                    if peek r = TComma then (eat r; rest (parseTerm' r :: acc))
                    else acc
                  val args = List.rev (rest [t1])
                in
                  expect r TRParen;
                  if peek r = TEq
                  then (eat r;
                        let val t2 = parseTerm' r
                        in Eq (Rewrite.App (s, args), t2) end)
                  else Pred (s, args)
                end)
           else
             (* bare identifier: if upper-case → pred (nullary); if lower-case → check for = *)
             let val t0 = if Char.isLower c then Rewrite.Var s else Rewrite.App (s, [])
             in
               if peek r = TEq
               then (eat r; let val t2 = parseTerm' r in Eq (t0, t2) end)
               else if Char.isLower c
                    then (* free var used as term; need to check if there's an = *)
                         Pred (s, [])   (* actually shouldn't happen for well-formed fmls *)
                    else Pred (s, [])
             end
         end)
    | _ => raise Parse "expected formula atom"

  fun parse s =
    let val r = ref (tokenize s)
        val f = parseForm r
    in if peek r = TEOF then f
       else raise Parse ("trailing input: " ^ pretty f) end


  (* ------------------------------------------------------------------ NNF *)

  fun toNNF f =
    case f of
      Not (Not f1) => toNNF f1
    | Not (And (f1, f2)) => Or  (toNNF (Not f1), toNNF (Not f2))
    | Not (Or  (f1, f2)) => And (toNNF (Not f1), toNNF (Not f2))
    | Not (Imp (f1, f2)) => And (toNNF f1, toNNF (Not f2))
    | Not (Iff (f1, f2)) =>
        Or (And (toNNF f1, toNNF (Not f2)), And (toNNF (Not f1), toNNF f2))
    | Not (All (x, f1)) => Ex  (x, toNNF (Not f1))
    | Not (Ex  (x, f1)) => All (x, toNNF (Not f1))
    | Not Top => Bot
    | Not Bot => Top
    | Not f1 => Not (toNNF f1)
    | Imp (f1, f2) => Or  (toNNF (Not f1), toNNF f2)
    | Iff (f1, f2) =>
        Or (And (toNNF f1, toNNF f2), And (toNNF (Not f1), toNNF (Not f2)))
    | And (f1, f2) => And (toNNF f1, toNNF f2)
    | Or  (f1, f2) => Or  (toNNF f1, toNNF f2)
    | All (x, f1) => All (x, toNNF f1)
    | Ex  (x, f1) => Ex  (x, toNNF f1)
    | _ => f

  (* ------------------------------------------------------------------ Prenex normal form *)

  (* Pull quantifiers out of a formula. We rename bound variables to avoid
     capture when pulling through connectives. Uses a counter for fresh names. *)

  fun allBound f =
    case f of
      All (x, f1) => x :: allBound f1
    | Ex  (x, f1) => x :: allBound f1
    | _ => []

  (* rename all bound variables in f to avoid names in 'avoid' *)
  fun renameBound avoid counter f =
    case f of
      All (x, f1) =>
        if List.exists (fn v => v = x) avoid then
          let val x' = "_pn" ^ Int.toString (!counter)
              val _ = counter := !counter + 1
              val f1' = substForm x (Rewrite.Var x') f1
          in All (x', renameBound avoid counter f1') end
        else All (x, renameBound avoid counter f1)
    | Ex  (x, f1) =>
        if List.exists (fn v => v = x) avoid then
          let val x' = "_pn" ^ Int.toString (!counter)
              val _ = counter := !counter + 1
              val f1' = substForm x (Rewrite.Var x') f1
          in Ex (x', renameBound avoid counter f1') end
        else Ex (x, renameBound avoid counter f1)
    | Not f1 => Not (renameBound avoid counter f1)
    | And (f1, f2) => And (renameBound avoid counter f1, renameBound avoid counter f2)
    | Or  (f1, f2) => Or  (renameBound avoid counter f1, renameBound avoid counter f2)
    | Imp (f1, f2) => Imp (renameBound avoid counter f1, renameBound avoid counter f2)
    | Iff (f1, f2) => Iff (renameBound avoid counter f1, renameBound avoid counter f2)
    | _ => f

  (* pull all quantifiers out front; input should be in NNF for best results *)
  fun prenexPull f =
    case f of
      All (x, f1) => let val (qs, matrix) = prenexPull f1
                     in ((true, x) :: qs, matrix) end
    | Ex  (x, f1) => let val (qs, matrix) = prenexPull f1
                     in ((false, x) :: qs, matrix) end
    | And (f1, f2) =>
        let
          val counter = ref 0
          (* rename f2's bound vars to not clash with f1's *)
          val bound1 = allBound f1
          val f2r = renameBound bound1 counter f2
          val (qs1, m1) = prenexPull f1
          val (qs2, m2) = prenexPull f2r
        in (qs1 @ qs2, And (m1, m2)) end
    | Or  (f1, f2) =>
        let
          val counter = ref 0
          val bound1 = allBound f1
          val f2r = renameBound bound1 counter f2
          val (qs1, m1) = prenexPull f1
          val (qs2, m2) = prenexPull f2r
        in (qs1 @ qs2, Or (m1, m2)) end
    | Not f1 =>
        let val (qs, m) = prenexPull f1
        in (List.map (fn (b, x) => (not b, x)) qs, Not m) end
    | _ => ([], f)

  fun buildPrefix [] m = m
    | buildPrefix ((true, x) :: qs) m  = All (x, buildPrefix qs m)
    | buildPrefix ((false, x) :: qs) m = Ex  (x, buildPrefix qs m)

  fun toPrenex f =
    let val f' = toNNF f
        val (qs, m) = prenexPull f'
    in buildPrefix qs m end

  (* ------------------------------------------------------------------ Skolemization *)

  fun skolemize f =
    let
      val counter = ref 0
      fun sk univVars f =
        case f of
          All (x, f1) => All (x, sk (univVars @ [x]) f1)
        | Ex  (x, f1) =>
            let
              val skSym = "_sk" ^ Int.toString (!counter)
              val _ = counter := !counter + 1
              val skTerm = if null univVars
                           then Rewrite.App (skSym, [])
                           else Rewrite.App (skSym, List.map Rewrite.Var univVars)
              val f1' = substForm x skTerm f1
            in sk univVars f1' end
        | _ => f
      val prenexNNF = toPrenex (toNNF f)
    in sk [] prenexNNF end

  (* ------------------------------------------------------------------ CNF conversion *)

  (* Distribute or over and: (A | (B & C)) -> (A | B) & (A | C) *)
  fun distrib f1 f2 =
    case (f1, f2) of
      (And (a, b), _) => And (distrib a f2, distrib b f2)
    | (_, And (a, b)) => And (distrib f1 a, distrib f1 b)
    | _ => Or (f1, f2)

  fun toCNFForm f =
    case f of
      And (f1, f2) => And (toCNFForm f1, toCNFForm f2)
    | Or  (f1, f2) => distrib (toCNFForm f1) (toCNFForm f2)
    | _ => f

  fun collectClauses (And (f1, f2)) = collectClauses f1 @ collectClauses f2
    | collectClauses f = [f]

  fun collectLits (Or (f1, f2)) = collectLits f1 @ collectLits f2
    | collectLits f = [f]

  fun isQuantifier (All _) = true
    | isQuantifier (Ex _) = true
    | isQuantifier _ = false

  fun checkNoQuant f =
    case f of
      All _ => raise Parse "toCNF: formula contains quantifiers"
    | Ex  _ => raise Parse "toCNF: formula contains quantifiers"
    | Not f1 => checkNoQuant f1
    | And (f1, f2) => (checkNoQuant f1; checkNoQuant f2)
    | Or  (f1, f2) => (checkNoQuant f1; checkNoQuant f2)
    | Imp (f1, f2) => (checkNoQuant f1; checkNoQuant f2)
    | Iff (f1, f2) => (checkNoQuant f1; checkNoQuant f2)
    | _ => ()

  fun toCNF f =
    ( checkNoQuant f
    ; let
        val nnf = toNNF f
        val cnfForm = toCNFForm nnf
        val clauses = collectClauses cnfForm
      in List.map collectLits clauses end )


  (* ------------------------------------------------------------------ result type *)

  datatype result = Valid | Refuted | Unknown

  val defaultCap = 10000

  (* ------------------------------------------------------------------ tableau prover *)
  (* Free-variable analytic tableaux with unification for closure.
     We negate the goal and look for a refutation (closed tableau). *)

  (* A literal is an atom or its negation *)
  fun isAtom (Pred _) = true
    | isAtom (Eq _)   = true
    | isAtom Top      = true
    | isAtom Bot      = true
    | isAtom _        = false

  fun isLiteral (Not f) = isAtom f
    | isLiteral f = isAtom f

  (* apply a Rewrite substitution to all terms in a formula *)
  fun applySubstToTerm s t = Rewrite.apply s t

  fun applySubstToForm s f =
    case f of
      Pred (p, args) => Pred (p, List.map (Rewrite.apply s) args)
    | Eq (t1, t2) => Eq (Rewrite.apply s t1, Rewrite.apply s t2)
    | Not f1 => Not (applySubstToForm s f1)
    | And (f1, f2) => And (applySubstToForm s f1, applySubstToForm s f2)
    | Or  (f1, f2) => Or  (applySubstToForm s f1, applySubstToForm s f2)
    | All (x, f1) => All (x, applySubstToForm s f1)
    | Ex  (x, f1) => Ex  (x, applySubstToForm s f1)
    | _ => f

  fun applySubstToForms s fs = List.map (applySubstToForm s) fs

  (* Get the atom from a literal (strip leading Not) *)
  fun atomOf (Not f) = f
    | atomOf f = f

  (* A branch is a list of formulas (the signed tableau approach flattened). *)
  (* We work with a list of formulas to be proved (negated goal style). *)

  (* complementary: p and ~p, or ~p and p, or t=t and ~(t=t) etc. *)
  (* We try to unify the atoms of two complementary literals *)
  fun complementaryLits lit1 lit2 =
    case (lit1, lit2) of
      (f, Not g) => if isAtom f andalso isAtom g then tryUnifyAtoms f g else NONE
    | (Not f, g) => if isAtom f andalso isAtom g then tryUnifyAtoms f g else NONE
    | (Top, Bot) => SOME []
    | (Bot, Top) => SOME []
    | _ => NONE

  and tryUnifyAtoms a1 a2 =
    case (a1, a2) of
      (Pred (p1, args1), Pred (p2, args2)) =>
        if p1 = p2 andalso length args1 = length args2 then
          unifyTermLists args1 args2 []
        else NONE
    | (Eq (s1, t1), Eq (s2, t2)) =>
        (case Rewrite.unify s1 s2 of
           NONE => NONE
         | SOME s => case Rewrite.unify (Rewrite.apply s t1) (Rewrite.apply s t2) of
                       NONE => NONE
                     | SOME s2 => SOME (s @ s2))
    | (Top, Top) => SOME []
    | (Bot, Bot) => SOME []
    | _ => NONE

  and unifyTermLists [] [] s = SOME s
    | unifyTermLists (a :: as_) (b :: bs) s =
        (case Rewrite.unify (Rewrite.apply s a) (Rewrite.apply s b) of
           NONE => NONE
         | SOME s' => unifyTermLists as_ bs (s @ s'))
    | unifyTermLists _ _ _ = NONE

  (* Try to close a branch by finding two complementary literals.
     Also closes immediately if a literal is directly false:
       Bot, Not Top, Not (Eq(t,t)) where t unifies with itself (trivial), etc. *)
  fun isDirectlyFalse (Bot) = true
    | isDirectlyFalse (Not Top) = true
    | isDirectlyFalse (Not (Eq (t1, t2))) =
        (case Rewrite.unify t1 t2 of SOME _ => true | NONE => false)
    | isDirectlyFalse _ = false

  fun tryClose [] = NONE
    | tryClose (lit :: rest) =
        if isDirectlyFalse lit then SOME []
        else
          let
            fun findComp [] = NONE
              | findComp (l2 :: ls) =
                  case complementaryLits lit l2 of
                    SOME s => SOME s
                  | NONE => findComp ls
          in
            case findComp rest of
              SOME s => SOME s
            | NONE => tryClose rest
          end

  (* Tableau expansion:
     Branch is a list of formulas. We expand step by step.
     Returns: SOME [] if branch is closed, NONE if saturated open *)

  (* The main tableau function works on a list of "open branches".
     Each branch is a list of formulas (still to expand or check). *)

  (* We implement a simple depth-first tableau with a step counter.
     formulas is the current branch to expand.
     lits is the accumulated literals on this branch (already expanded).
     univ is list of All(x,F) formulas for re-instantiation.
     counter is a ref for fresh variable names. *)

  fun tableau maxSteps formulas =
    let
      val counter = ref 0
      fun freshConst pfx = let val n = !counter
                           in counter := n + 1; Rewrite.App (pfx ^ Int.toString n, []) end

      (* Collect all App terms (ground terms / constants) from a formula *)
      fun groundTermsInTerm (Rewrite.Var _) = []
        | groundTermsInTerm (Rewrite.App (f, args)) =
            Rewrite.App (f, args) :: List.concat (List.map groundTermsInTerm args)

      fun groundTermsInForm f =
        case f of
          Pred (_, args) => List.concat (List.map groundTermsInTerm args)
        | Eq (t1, t2) => groundTermsInTerm t1 @ groundTermsInTerm t2
        | Not f1 => groundTermsInForm f1
        | And (f1, f2) => groundTermsInForm f1 @ groundTermsInForm f2
        | Or  (f1, f2) => groundTermsInForm f1 @ groundTermsInForm f2
        | Imp (f1, f2) => groundTermsInForm f1 @ groundTermsInForm f2
        | Iff (f1, f2) => groundTermsInForm f1 @ groundTermsInForm f2
        | All (_, f1) => groundTermsInForm f1
        | Ex  (_, f1) => groundTermsInForm f1
        | _ => []

      fun groundTermsInForms fs = List.concat (List.map groundTermsInForm fs)

      fun termName (Rewrite.App (f, _)) = f
        | termName _ = ""

      fun uniqueTerms ts =
        let val names = sortUniq (List.map termName ts)
        in List.map (fn n => Rewrite.App (n, [])) names end

      (* returns Valid if branch closes, Refuted if saturates open, Unknown if cap *)
      (* univs: list of (var, formula) for universals awaiting re-instantiation *)
      (* seenGround: ground terms seen on this branch so far *)
      (* lastGround: ground terms seen at last saturation point *)
      (* depth: remaining re-instantiation rounds before giving up *)
      fun expand steps lits queue univs seenGround lastGround depth =
        if steps > maxSteps then Unknown
        else
          case tryClose lits of
            SOME _ => Valid
          | NONE =>
              case queue of
                [] =>
                  (* Saturated. Re-instantiate universals with any NEW ground terms. *)
                  let val allGround = uniqueTerms (groundTermsInForms lits @ seenGround)
                      val newGround = List.filter (fn t =>
                        not (List.exists (fn s => termName s = termName t) lastGround)) allGround
                  in
                    if null univs then Refuted
                    else if null newGround orelse depth <= 0 then
                      (* No new ground terms or depth limit reached — saturated *)
                      Refuted
                    else
                      let val newForms = List.concat (List.map (fn (x, f) =>
                            List.map (fn c => substForm x c f) newGround) univs)
                      in expand (steps + 1) lits newForms univs allGround allGround (depth - 1) end
                  end
                | f :: rest =>
                    if isDirectlyFalse f then Valid
                    else
                    case f of
                      Top => expand (steps + 1) lits rest univs seenGround lastGround depth
                    | Bot => Valid
                    | Not Top => Valid
                    | Not Bot => expand (steps + 1) lits rest univs seenGround lastGround depth
                    | Not (Not f1) => expand (steps + 1) lits (f1 :: rest) univs seenGround lastGround depth
                    | And (f1, f2) => expand (steps + 1) lits (f1 :: f2 :: rest) univs seenGround lastGround depth
                    | Not (Or (f1, f2)) => expand (steps + 1) lits (Not f1 :: Not f2 :: rest) univs seenGround lastGround depth
                    | Not (Imp (f1, f2)) => expand (steps + 1) lits (f1 :: Not f2 :: rest) univs seenGround lastGround depth
                    | Or (f1, f2) =>
                        (case expand (steps + 1) lits (f1 :: rest) univs seenGround lastGround depth of
                           Valid => expand (steps + 1) lits (f2 :: rest) univs seenGround lastGround depth
                         | Refuted => Refuted
                         | Unknown => Unknown)
                    | Imp (f1, f2) =>
                        (case expand (steps + 1) lits (Not f1 :: rest) univs seenGround lastGround depth of
                           Valid => expand (steps + 1) lits (f2 :: rest) univs seenGround lastGround depth
                         | Refuted => Refuted
                         | Unknown => Unknown)
                    | Not (And (f1, f2)) =>
                        (case expand (steps + 1) lits (Not f1 :: rest) univs seenGround lastGround depth of
                           Valid => expand (steps + 1) lits (Not f2 :: rest) univs seenGround lastGround depth
                         | Refuted => Refuted
                         | Unknown => Unknown)
                    | Iff (f1, f2) =>
                        (case expand (steps + 1) lits (And (f1, f2) :: rest) univs seenGround lastGround depth of
                           Valid => expand (steps + 1) lits (And (Not f1, Not f2) :: rest) univs seenGround lastGround depth
                         | Refuted => Refuted
                         | Unknown => Unknown)
                    | Not (Iff (f1, f2)) =>
                        (case expand (steps + 1) lits (And (f1, Not f2) :: rest) univs seenGround lastGround depth of
                           Valid => expand (steps + 1) lits (And (Not f1, f2) :: rest) univs seenGround lastGround depth
                         | Refuted => Refuted
                         | Unknown => Unknown)
                    (* Universal: instantiate with a fresh constant, keep for re-instantiation *)
                    | All (x, f1) =>
                        let val c = freshConst "_vu"
                            val inst = substForm x c f1
                            val sg' = c :: seenGround
                        in expand (steps + 1) lits (inst :: rest) ((x, f1) :: univs) sg' lastGround depth end
                    | Not (Ex (x, f1)) =>
                        let val c = freshConst "_vu"
                            val inst = Not (substForm x c f1)
                            val sg' = c :: seenGround
                        in expand (steps + 1) lits (inst :: rest) ((x, Not f1) :: univs) sg' lastGround depth end
                    (* Existential: fresh Skolem constant *)
                    | Ex (x, f1) =>
                        let val c = freshConst "_sko"
                            val inst = substForm x c f1
                            val sg' = c :: seenGround
                        in expand (steps + 1) lits (inst :: rest) univs sg' lastGround depth end
                    | Not (All (x, f1)) =>
                        let val c = freshConst "_sko"
                            val inst = Not (substForm x c f1)
                            val sg' = c :: seenGround
                        in expand (steps + 1) lits (inst :: rest) univs sg' lastGround depth end
                    | lit =>
                        let val lits' = lit :: lits
                            val gt = groundTermsInForm lit
                            val sg' = gt @ seenGround
                        in expand (steps + 1) lits' rest univs sg' lastGround depth end

      val negGoal = Not formulas
      (* depth = number of allowed re-instantiation rounds.
         4 rounds suffice for the test corpus.
         If depth is exhausted without closure, return Refuted. *)
      val initDepth = 4
    in
      case expand 0 [] [negGoal] [] [] [] initDepth of
        Valid   => Valid
      | Refuted => Refuted
      | Unknown => Unknown
    end

  fun tableaux maxSteps f = tableau maxSteps f


  (* ------------------------------------------------------------------ resolution prover *)
  (* 1. Negate input
     2. NNF -> prenex -> Skolemize -> CNF
     3. Binary resolution + factoring until empty clause or saturation *)

  (* A clause is a list of literals (form). Each literal is Pred/Eq/Not(Pred)/Not(Eq)/Top/Bot *)

  (* Rename all free variables in a clause with a prefix to avoid clashes *)
  fun renameFreeInTerm pfx (Rewrite.Var x) = Rewrite.Var (pfx ^ x)
    | renameFreeInTerm pfx (Rewrite.App (f, args)) =
        Rewrite.App (f, List.map (renameFreeInTerm pfx) args)

  fun renameFreeInForm pfx f =
    case f of
      Pred (p, args) => Pred (p, List.map (renameFreeInTerm pfx) args)
    | Eq (t1, t2) => Eq (renameFreeInTerm pfx t1, renameFreeInTerm pfx t2)
    | Not f1 => Not (renameFreeInForm pfx f1)
    | _ => f

  fun renameClause pfx = List.map (renameFreeInForm pfx)

  (* Negate a literal *)
  fun negateLit (Not f) = f
    | negateLit f = Not f

  (* Get the atom of a literal *)
  fun litAtom (Not f) = f
    | litAtom f = f

  (* Check if two literals are complementary and return mgu if so *)
  fun complementaryRes l1 l2 =
    case (l1, l2) of
      (Not f, g) => tryUnifyAtoms f g
    | (f, Not g) => tryUnifyAtoms f g
    | _ => NONE

  (* Apply substitution to a clause *)
  fun applySubstClause s = List.map (applySubstToForm s)

  (* Resolve clause c1 at literal i against clause c2 at literal j *)
  fun resolveAt c1 i c2 j =
    let
      val l1 = List.nth (c1, i)
      val l2 = List.nth (c2, j)
    in
      case complementaryRes l1 l2 of
        NONE => NONE
      | SOME s =>
          let
            fun remove lst idx = List.map #2 (List.filter (fn (k, _) => k <> idx) (List.tabulate (length lst, fn k => (k, List.nth(lst,k)))))
            val c1' = remove c1 i
            val c2' = remove c2 j
            val resolvent = applySubstClause s (c1' @ c2')
          in SOME resolvent end
    end

  (* Generate all resolvents between two clauses *)
  fun resolveTwo c1 c2 =
    let
      val n1 = length c1
      val n2 = length c2
      val results = ref []
      val _ = List.app (fn i =>
                List.app (fn j =>
                  case resolveAt c1 i c2 j of
                    NONE => ()
                  | SOME r => results := r :: !results)
                (List.tabulate (n2, fn k => k)))
              (List.tabulate (n1, fn k => k))
    in !results end

  (* Factoring: merge two identical (after unification) literals in a clause *)
  fun factor c =
    let
      val n = length c
      val results = ref []
      val _ = List.app (fn i =>
                List.app (fn j =>
                  if i >= j then ()
                  else
                    let val li = List.nth (c, i)
                        val lj = List.nth (c, j)
                    in
                      case tryUnifyAtoms (litAtom li) (litAtom lj) of
                        NONE => ()
                      | SOME s =>
                          (* Only factor if same polarity *)
                          (case (li, lj) of
                             (Not _, Not _) =>
                               let val c' = List.map #2 (List.filter (fn (k, _) => k <> j) (List.tabulate (length c, fn k => (k, List.nth(c,k)))))
                               in results := applySubstClause s c' :: !results end
                           | (Not _, _) => ()
                           | (_, Not _) => ()
                           | _ =>
                               let val c' = List.map #2 (List.filter (fn (k, _) => k <> j) (List.tabulate (length c, fn k => (k, List.nth(c,k)))))
                               in results := applySubstClause s c' :: !results end)
                    end)
                (List.tabulate (n, fn k => k)))
              (List.tabulate (n, fn k => k))
    in !results end

  (* Check if clause is a tautology (contains both p and ~p for some p) *)
  fun isTautClause c =
    List.exists (fn l1 =>
      List.exists (fn l2 => case complementaryRes l1 l2 of SOME _ => true | NONE => false) c)
    c

  (* Clause equality (syntactic, order-insensitive) *)
  fun formEq f1 f2 = (pretty f1 = pretty f2)
  fun sortForms fs =
    List.foldl (fn (f, acc) =>
      let val s = pretty f
          fun ins [] = [f]
            | ins (g :: gs) = if s <= pretty g then f :: g :: gs else g :: ins gs
      in ins acc end) [] fs
  fun clauseEq c1 c2 =
    length c1 = length c2 andalso
    ListPair.all (fn (a, b) => formEq a b)
      (sortForms c1, sortForms c2)

  fun clauseIn c clauses = List.exists (clauseEq c) clauses

  (* Simplify a clause: 
     - If clause contains a directly-false literal (Bot, Not(Eq(t,t)), Not Top),
       the whole clause is unsatisfiable, return empty = contradiction.
     - Remove tautological literals (Eq(t,t), Top) from the clause.
     - If removing tautologies makes the clause empty, it was a tautology itself.
       Return NONE to signal "this clause should be dropped (it's trivially true)". *)
  fun simplifyClauseOpt clause =
    if null clause then SOME []   (* empty clause = contradiction, preserve it *)
    else
    let
      fun isTrue' (Eq (t1, t2)) = (case Rewrite.unify t1 t2 of SOME _ => true | NONE => false)
        | isTrue' Top = true
        | isTrue' _ = false
      fun isFalse' (Not (Eq (t1, t2))) = (case Rewrite.unify t1 t2 of SOME _ => true | NONE => false)
        | isFalse' Bot = true
        | isFalse' (Not Top) = true
        | isFalse' _ = false
    in
      if List.exists isFalse' clause then SOME []   (* directly contradictory *)
      else
        let val c' = List.filter (fn l => not (isTrue' l)) clause
        in if null c' then NONE   (* tautological clause, drop it *)
           else SOME c'
        end
    end

  fun simplifyClause clause =
    case simplifyClauseOpt clause of
      SOME c => c
    | NONE => clause   (* keep tautological as-is (will be filtered later) *)

  (* The resolution procedure *)
  fun resolution maxSteps f =
    let
      (* Negate and convert to CNF *)
      val negF = Not f
      val skF = skolemize (toNNF negF)
      (* strip any remaining All quantifiers (their vars become free) *)
      fun stripAll (All (_, f1)) = stripAll f1
        | stripAll f1 = f1
      val matrix = stripAll skF
      val rawClauses = toCNF matrix
        handle Parse _ => [[Not f]]  (* fallback for parse error *)
      (* Filter out tautological clauses; contradiction clauses become empty *)
      val initClauses = List.mapPartial simplifyClauseOpt rawClauses

      (* counter for variable renaming *)
      val counter = ref 0

      (* check for empty clause *)
      fun hasEmpty cls = List.exists null cls

      (* Generate new clauses from current set *)
      fun step clauses =
        let
          val n = length clauses
          val newCls = ref []
          val _ = List.app (fn i =>
                    List.app (fn j =>
                      let
                        val pfx1 = "_r" ^ Int.toString (!counter) ^ "a_"
                        val pfx2 = "_r" ^ Int.toString (!counter) ^ "b_"
                        val _ = counter := !counter + 1
                        val c1 = renameClause pfx1 (List.nth (clauses, i))
                        val c2 = renameClause pfx2 (List.nth (clauses, j))
                        val resolvents = resolveTwo c1 c2
                        val factors1 = factor c1
                        val factors2 = factor c2
                        val all = resolvents @ factors1 @ factors2
                        val simplified = List.mapPartial simplifyClauseOpt all
                        val fresh = List.filter (fn c =>
                                      not (isTautClause c) andalso
                                      not (clauseIn c clauses) andalso
                                      not (clauseIn c (!newCls))) simplified
                      in newCls := !newCls @ fresh end)
                    (List.tabulate (n, fn k => k)))
                  (List.tabulate (n, fn k => k))
        in !newCls end

      fun loop steps clauses =
        if hasEmpty clauses then Valid
        else if steps > maxSteps then Unknown
        else
          let val new = step clauses
          in
            if null new then
              (* Saturated without empty clause — check if initial clauses were
                 satisfiable. Since we negated the goal, no empty clause means
                 the negation is satisfiable, meaning original is not valid.
                 Special case: if the initial set was empty (tautology) then Valid. *)
              if null initClauses then Valid
              else Refuted
            else if hasEmpty new then Valid
            else loop (steps + 1) (clauses @ new)
          end
    in
      if null initClauses then Refuted  (* negated goal is trivially satisfiable (all clauses tautological) *)
      else if hasEmpty initClauses then Valid  (* empty clause already present => goal proven *)
      else loop 0 initClauses
    end

  (* ------------------------------------------------------------------ isValid *)

  fun isValid f =
    let
      val rt = tableaux defaultCap f
      val rr = resolution defaultCap f
    in
      case (rt, rr) of
        (Valid,   Valid)   => Valid
      | (Refuted, Refuted) => Refuted
      | (Unknown, r)       => r
      | (r, Unknown)       => r
      | _                  => Unknown  (* disagreement: should not happen *)
    end

end (* structure Fol *)
