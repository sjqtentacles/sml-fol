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
    | Rewrite.App (f, []) =>
        (* a bare lower-case name would read back as a variable *)
        if f <> "" andalso Char.isLower (String.sub (f, 0)) then f ^ "()" else f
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
    | All (x, f1) => List.filter (fn v => v <> x) (freeVarsAcc f1 []) @ acc
    | Ex  (x, f1) => List.filter (fn v => v <> x) (freeVarsAcc f1 []) @ acc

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
        val t = parseTerm' r
    in if peek r = TEOF then t
       else raise Parse ("trailing input: " ^ prettyTerm t) end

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
                (* 0-ary: a constant if '=' follows, else a predicate *)
                (eat r;
                 if peek r = TEq
                 then (eat r; let val t2 = parseTerm' r
                              in Eq (Rewrite.App (s, []), t2) end)
                 else Pred (s, []))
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

  (* every variable name in f, free or bound *)
  fun allNames f =
    case f of
      Pred (_, args) => List.concat (List.map termFreeVars args)
    | Eq (t1, t2) => termFreeVars t1 @ termFreeVars t2
    | Not f1 => allNames f1
    | And (f1, f2) => allNames f1 @ allNames f2
    | Or  (f1, f2) => allNames f1 @ allNames f2
    | Imp (f1, f2) => allNames f1 @ allNames f2
    | Iff (f1, f2) => allNames f1 @ allNames f2
    | All (x, f1) => x :: allNames f1
    | Ex  (x, f1) => x :: allNames f1
    | _ => []

  (* Rename bound variables apart: afterwards no two quantifiers bind the same
     name and none binds a free variable of f, so quantifiers can be pulled out
     without capture. The first use of a name is kept; later ones get primes. *)
  fun renameApart f =
    let
      val names = sortUniq (allNames f)
      val taken = ref (freeVars f)
      fun fresh x =
        let val x' = if List.exists (fn v => v = x) (!taken)
                     then freshen (x ^ "'") (!taken @ names) else x
        in taken := x' :: !taken; x' end
      fun bind env x = let val x' = fresh x in (x', (x, Rewrite.Var x') :: env) end
      (* env: bound name -> new name, innermost first *)
      fun go env f =
        case f of
          Pred (p, args) => Pred (p, List.map (Rewrite.apply env) args)
        | Eq (t1, t2) => Eq (Rewrite.apply env t1, Rewrite.apply env t2)
        | Not f1 => Not (go env f1)
        | And (f1, f2) => let val g1 = go env f1 in And (g1, go env f2) end
        | Or  (f1, f2) => let val g1 = go env f1 in Or  (g1, go env f2) end
        | Imp (f1, f2) => let val g1 = go env f1 in Imp (g1, go env f2) end
        | Iff (f1, f2) => let val g1 = go env f1 in Iff (g1, go env f2) end
        | All (x, f1) => let val (x', env') = bind env x in All (x', go env' f1) end
        | Ex  (x, f1) => let val (x', env') = bind env x in Ex  (x', go env' f1) end
        | _ => f
    in go [] f end

  (* pull all quantifiers out front; input must be in NNF and renamed apart *)
  fun prenexPull f =
    case f of
      All (x, f1) => let val (qs, matrix) = prenexPull f1
                     in ((true, x) :: qs, matrix) end
    | Ex  (x, f1) => let val (qs, matrix) = prenexPull f1
                     in ((false, x) :: qs, matrix) end
    | And (f1, f2) =>
        let val (qs1, m1) = prenexPull f1
            val (qs2, m2) = prenexPull f2
        in (qs1 @ qs2, And (m1, m2)) end
    | Or  (f1, f2) =>
        let val (qs1, m1) = prenexPull f1
            val (qs2, m2) = prenexPull f2
        in (qs1 @ qs2, Or (m1, m2)) end
    | Not f1 =>
        let val (qs, m) = prenexPull f1
        in (List.map (fn (b, x) => (not b, x)) qs, Not m) end
    | _ => ([], f)

  fun buildPrefix [] m = m
    | buildPrefix ((true, x) :: qs) m  = All (x, buildPrefix qs m)
    | buildPrefix ((false, x) :: qs) m = Ex  (x, buildPrefix qs m)

  fun toPrenex f =
    let val f' = renameApart (toNNF f)
        val (qs, m) = prenexPull f'
    in buildPrefix qs m end

  (* ------------------------------------------------------------------ Skolemization *)

  (* the function and constant symbols of a formula *)
  fun funSyms f =
    let
      fun inTerm (Rewrite.Var _) = []
        | inTerm (Rewrite.App (g, args)) = g :: List.concat (List.map inTerm args)
      fun go f =
        case f of
          Pred (_, args) => List.concat (List.map inTerm args)
        | Eq (t1, t2) => inTerm t1 @ inTerm t2
        | Not f1 => go f1
        | And (f1, f2) => go f1 @ go f2
        | Or  (f1, f2) => go f1 @ go f2
        | Imp (f1, f2) => go f1 @ go f2
        | Iff (f1, f2) => go f1 @ go f2
        | All (_, f1) => go f1
        | Ex  (_, f1) => go f1
        | _ => []
    in sortUniq (go f) end

  (* the next generated symbol pfx<n>, skipping the symbols in `used` *)
  fun freshSym used pfx counter =
    let val name = pfx ^ Int.toString (!counter)
    in counter := !counter + 1
     ; if List.exists (fn s => s = name) used
       then freshSym used pfx counter else name
    end

  fun skolemize f =
    let
      val used = funSyms f
      val counter = ref 0
      fun sk univVars f =
        case f of
          All (x, f1) => All (x, sk (univVars @ [x]) f1)
        | Ex  (x, f1) =>
            let
              val skSym = freshSym used "_sk" counter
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

  (* The number of inferences a prover may make. `maxSteps` once counted rounds
     (resolution) or the length of a branch (tableaux), so callers pass small
     values that stood for a lot of work: allow at least defaultCap. *)
  fun budget maxSteps =
    if maxSteps < 0 then 0 else Int.max (maxSteps, defaultCap)

  (* ------------------------------------------------------------------ shared by both provers *)

  (* A formula is valid iff its universal closure is, so free variables stand
     for arbitrary individuals. *)
  fun close f = List.foldr All f (freeVars f)

  (* Total order on terms: size, then symbol, then arguments left to right.
     On ground terms it is well-founded and stable under contexts. `cmpVar`
     orders variable names. *)
  fun cmpTerm cmpVar (t1, t2) =
    case (t1, t2) of
      (Rewrite.Var x, Rewrite.Var y) => cmpVar (x, y)
    | (Rewrite.Var _, _) => LESS
    | (_, Rewrite.Var _) => GREATER
    | (Rewrite.App (f, args1), Rewrite.App (g, args2)) =>
        (case Int.compare (Rewrite.size t1, Rewrite.size t2) of
           EQUAL => (case String.compare (f, g) of
                       EQUAL => cmpTerms cmpVar (args1, args2)
                     | ord => ord)
         | ord => ord)
  and cmpTerms _ ([], []) = EQUAL
    | cmpTerms _ ([], _) = LESS
    | cmpTerms _ (_, []) = GREATER
    | cmpTerms cmpVar (t1 :: ts1, t2 :: ts2) =
        (case cmpTerm cmpVar (t1, t2) of
           EQUAL => cmpTerms cmpVar (ts1, ts2)
         | ord => ord)

  (* ------------------------------------------------------------------ tableau prover *)
  (* We negate the closed goal and look for a refutation (closed tableau).
     Universals are instantiated with the ground terms of their branch, one term
     at a time and every universal in turn. Equality is built in: the positive
     equations of a branch are kept as a convergent ground rewrite system, and
     every literal is kept in normal form.

     When nothing is left to do on an open branch, its terms (up to its
     equations) are the domain of a counter-model. *)

  type rules = (term * term) list
  type branch =
    { rules : rules            (* from the positive equations *)
    , pos   : form list        (* true atoms, normalized, without equations *)
    , neg   : form list        (* false atoms, normalized *)
    , terms : term list        (* ground terms so far, newest first *)
    , count : int              (* length of terms *)
    , univs : (string * form * int) list }   (* All (x, f), terms used so far *)

  fun termEq t1 t2 = Rewrite.termEq t1 t2

  fun normTerm (rules : rules) t =
    if null rules then t
    else
      case t of
        Rewrite.Var _ => t
      | Rewrite.App (f, args) =>
          let val t' = Rewrite.App (f, List.map (normTerm rules) args)
          in case List.find (fn (l, _) => termEq l t') rules of
               SOME (_, r) => normTerm rules r
             | NONE => t'
          end

  fun contains l t =
    termEq l t orelse
    (case t of Rewrite.App (_, args) => List.exists (contains l) args
             | _ => false)

  (* Add ground equations, keeping the rules convergent. Also returns the new
     left-hand sides. *)
  fun addEqs [] (rules : rules, added) = (rules, added)
    | addEqs ((s, t) :: rest) (rules, added) =
        let
          val s' = normTerm rules s
          val t' = normTerm rules t
          fun add (l, r) =
            let val (old, keep) = List.partition (fn (l', _) => contains l l') rules
            in addEqs (old @ rest) ((l, r) :: keep, l :: added) end
        in
          case cmpTerm String.compare (s', t') of
            EQUAL => addEqs rest (rules, added)
          | GREATER => add (s', t')
          | LESS => add (t', s')
        end

  fun normAtom rules (Pred (p, args)) = Pred (p, List.map (normTerm rules) args)
    | normAtom rules (Eq (t1, t2)) = Eq (normTerm rules t1, normTerm rules t2)
    | normAtom _ f = f

  fun atomEq (Pred (p, args1)) (Pred (q, args2)) =
        p = q andalso termEq (Rewrite.App ("", args1)) (Rewrite.App ("", args2))
    | atomEq (Eq (s1, t1)) (Eq (s2, t2)) = termEq s1 s2 andalso termEq t1 t2
    | atomEq _ _ = false

  fun atomTerms (Pred (_, args)) = args
    | atomTerms (Eq (t1, t2)) = [t1, t2]
    | atomTerms _ = []

  fun atomIn a atoms = List.exists (atomEq a) atoms

  fun addTerm (t, (terms, count)) =
    if List.exists (termEq t) terms then (terms, count)
    else
      let
        val (terms, count) =
          case t of Rewrite.App (_, args) => List.foldl addTerm (terms, count) args
                  | _ => (terms, count)
      in (t :: terms, count + 1) end

  (* Add a ground literal to a branch; NONE if that closes it. *)
  fun addLit ({rules, pos, neg, terms, count, univs} : branch) (isPos, atom) =
    let
      val (terms, count) =
        List.foldl addTerm (terms, count) (atomTerms atom)
      fun branch (rules, pos, neg) =
        SOME ({ rules = rules, pos = pos, neg = neg
              , terms = terms, count = count, univs = univs } : branch)
      fun trivial (Eq (t1, t2)) = termEq t1 t2
        | trivial _ = false
      fun insert a atoms = if atomIn a atoms then atoms else a :: atoms
      val a = normAtom rules atom
    in
      case (isPos, a) of
        (true,  Bot) => NONE
      | (false, Top) => NONE
      | (true,  Top) => branch (rules, pos, neg)
      | (false, Bot) => branch (rules, pos, neg)
      | (true,  Eq (t1, t2)) =>
          if termEq t1 t2 then branch (rules, pos, neg)
          else
            let
              val (rules', added) = addEqs [(t1, t2)] (rules, [])
              fun norm a =
                if List.exists (fn l => List.exists (contains l) (atomTerms a)) added
                then normAtom rules' a else a
              val pos' = List.map norm pos
              val neg' = List.map norm neg
            in
              if List.exists (fn n => trivial n orelse atomIn n pos') neg'
              then NONE else branch (rules', pos', neg')
            end
      | (true,  _) => if atomIn a neg then NONE else branch (rules, insert a pos, neg)
      | (false, _) => if trivial a orelse atomIn a pos then NONE
                      else branch (rules, pos, insert a neg)
    end

  (* One proof attempt for a closed formula to be refuted. `steps` counts over
     all branches, and a large literal counts for more than one. An existential
     gets a fresh constant; with `reuse` the terms at hand are tried as
     witnesses first, which finds finite counter-models where fresh constants
     alone would go on for ever. *)
  fun tableau maxSteps reuse goal =
    let
      val used = funSyms goal
      val counter = ref 0
      fun freshConst pfx = Rewrite.App (freshSym used pfx counter, [])
      val steps = ref 0

      (* queue: formulas to expand; splits: pending two-way branchings, done
         only when the queue is empty *)
      fun expand (br : branch) queue splits =
        if !steps >= maxSteps then Unknown
        else
          ( steps := !steps + 1
          ; case queue of
              f :: rest => expandForm br f rest splits
            | [] =>
                case splits of
                  (f1, f2) :: splits' =>
                    (case expand br [f1] splits' of
                       Valid => expand br [f2] splits'
                     | r => r)
                | [] => instantiate br )

      and expandForm br f rest splits =
        let
          fun split (f1, f2) = expand br rest (splits @ [(f1, f2)])
          fun literal (isPos, atom) =
            ( steps := !steps + Rewrite.size (Rewrite.App ("", atomTerms atom)) div 10
            ; case addLit br (isPos, atom) of
                NONE => Valid
              | SOME br' => expand br' rest splits )
        in
          case f of
            And (f1, f2) => expand br (f1 :: f2 :: rest) splits
          | Or  (f1, f2) => split (f1, f2)
          | Imp (f1, f2) => split (Not f1, f2)
          | Iff (f1, f2) => split (And (f1, f2), And (Not f1, Not f2))
          | All (x, f1) =>
              let val {rules, pos, neg, terms, count, univs} = br
              in expand { rules = rules, pos = pos, neg = neg, terms = terms
                        , count = count, univs = univs @ [(x, f1, 0)] } rest splits end
          | Ex  (x, f1) =>
              let
                fun new () =
                  expand br (substForm x (freshConst "_sko") f1 :: rest) splits
                fun try [] = new ()
                  | try (t :: ts) =
                      (case expand br (substForm x t f1 :: rest) splits of
                         Refuted => Refuted
                       | _ => try ts)
              in if reuse then try (List.rev (#terms br)) else new () end
          | Not (Not f1) => expand br (f1 :: rest) splits
          | Not (And (f1, f2)) => split (Not f1, Not f2)
          | Not (Or  (f1, f2)) => expand br (Not f1 :: Not f2 :: rest) splits
          | Not (Imp (f1, f2)) => expand br (f1 :: Not f2 :: rest) splits
          | Not (Iff (f1, f2)) => split (And (f1, Not f2), And (Not f1, f2))
          | Not (All (x, f1)) => expand br (Ex  (x, Not f1) :: rest) splits
          | Not (Ex  (x, f1)) => expand br (All (x, Not f1) :: rest) splits
          | Not atom => literal (false, atom)
          | atom => literal (true, atom)
        end

      (* Give the first universal that has not seen every term its next one, and
         move it to the back. Refuted when there is none: the branch is
         saturated. *)
      and instantiate (br as {rules, pos, neg, terms, count, univs} : branch) =
        let
          fun with' (terms, count, univs) =
            { rules = rules, pos = pos, neg = neg
            , terms = terms, count = count, univs = univs }
          fun pick _ [] = Refuted
            | pick front ((u as (x, f1, k)) :: rest) =
                if k >= count then pick (u :: front) rest
                else
                  let
                    val t = List.nth (terms, count - 1 - k)
                    val univs = List.revAppend (front, rest @ [(x, f1, k + 1)])
                    val n = normTerm rules t
                  in
                    if termEq n t
                    then expand (with' (terms, count, univs)) [substForm x t f1] []
                    else
                      (* the equal, smaller term n takes the place of t *)
                      let val (terms, count) = addTerm (n, (terms, count))
                      in expand (with' (terms, count, univs)) [] [] end
                  end
        in
          if null univs then Refuted
          else if count = 0 then expand (with' ([freshConst "_vu"], 1, univs)) [] []
          else pick [] univs
        end
    in
      expand { rules = [], pos = [], neg = [], terms = [], count = 0, univs = [] }
        [goal] []
    end

  fun tableaux maxSteps f =
    let val goal = Not (close f)
        val limit = budget maxSteps
    in case tableau limit false goal of
         Unknown => tableau limit true goal
       | r => r
    end


  (* ------------------------------------------------------------------ resolution prover *)
  (* 1. Close and negate the input
     2. NNF -> prenex -> Skolemize -> CNF
     3. Binary resolution, factoring, paramodulation and equality resolution
        until the empty clause or saturation

     A clause is a list of literals: Pred/Eq/Not(Pred)/Not(Eq)/Top/Bot, all its
     variables universally quantified. *)

  fun cmpLit cmpVar (l1, l2) =
    let
      fun rank (Pred _) = 0
        | rank (Eq _) = 1
        | rank (Not (Pred _)) = 2
        | rank _ = 3
      fun parts (Pred (p, args)) = (p, args)
        | parts (Eq (t1, t2)) = ("", [t1, t2])
        | parts (Not f) = parts f
        | parts _ = ("", [])
      val (p, args1) = parts l1
      val (q, args2) = parts l2
    in
      case Int.compare (rank l1, rank l2) of
        EQUAL => (case String.compare (p, q) of
                    EQUAL => cmpTerms cmpVar (args1, args2)
                  | ord => ord)
      | ord => ord
    end

  fun cmpClause ([], []) = EQUAL
    | cmpClause ([], _) = LESS
    | cmpClause (_, []) = GREATER
    | cmpClause (l1 :: c1, l2 :: c2) =
        (case cmpLit String.compare (l1, l2) of
           EQUAL => cmpClause (c1, c2)
         | ord => ord)

  (* sort, orient equations, and drop repeated literals *)
  fun sortLits cmpVar c =
    let
      fun orient (Eq (t1, t2)) =
            if cmpTerm cmpVar (t1, t2) = GREATER then Eq (t2, t1) else Eq (t1, t2)
        | orient (Not f) = Not (orient f)
        | orient f = f
      fun ins (l, []) = [l]
        | ins (l, m :: ms) =
            (case cmpLit cmpVar (l, m) of
               LESS => l :: m :: ms
             | EQUAL => if cmpLit String.compare (l, m) = EQUAL then m :: ms
                        else m :: ins (l, ms)
             | GREATER => m :: ins (l, ms))
    in List.foldl ins [] (List.map orient c) end

  fun mapLit f (Pred (p, args)) = Pred (p, List.map f args)
    | mapLit f (Eq (t1, t2)) = Eq (f t1, f t2)
    | mapLit f (Not l) = Not (mapLit f l)
    | mapLit _ l = l

  fun applySubstClause s = List.map (mapLit (Rewrite.apply s))

  (* Rename the variables of a clause to x0, x1, ... in order of occurrence,
     after sorting its literals with all variables taken as equal. Clauses that
     differ only in variable names then coincide (or, where that sort leaves
     ties, fall into finitely many forms), so saturation is noticed. *)
  fun canonical c =
    let
      val c1 = sortLits (fn _ => EQUAL) c
      fun vars (Pred (_, args)) = List.concat (List.map termFreeVars args)
        | vars (Eq (t1, t2)) = termFreeVars t1 @ termFreeVars t2
        | vars (Not l) = vars l
        | vars _ = []
      fun number (x, (s, n)) =
        if List.exists (fn (y, _) => y = x) s then (s, n)
        else ((x, Rewrite.Var ("x" ^ Int.toString n)) :: s, n + 1)
      val (s, _) = List.foldl number ([], 0) (List.concat (List.map vars c1))
    in sortLits String.compare (applySubstClause s c1) end

  (* Drop literals that are false in every model; NONE if the clause is true in
     every model. *)
  fun simplifyClauseOpt clause =
    let
      fun isTrue Top = true
        | isTrue (Not Bot) = true
        | isTrue (Eq (t1, t2)) = termEq t1 t2
        | isTrue _ = false
      fun isFalse Bot = true
        | isFalse (Not f) = isTrue f
        | isFalse _ = false
      val c = canonical (List.filter (not o isFalse) clause)
      fun hasNegation (Not _) = false
        | hasNegation l =
            List.exists (fn m => cmpLit String.compare (Not l, m) = EQUAL) c
    in
      if List.exists isTrue clause orelse List.exists hasNegation c then NONE
      else SOME c
    end

  (* most general unifier of two argument lists *)
  fun unifyArgs args1 args2 =
    Rewrite.unify (Rewrite.App ("", args1)) (Rewrite.App ("", args2))

  fun unifyAtoms (Pred (p, args1)) (Pred (q, args2)) =
        if p = q then unifyArgs args1 args2 else NONE
    | unifyAtoms _ _ = NONE

  (* each element with the list of the others *)
  fun picks [] = []
    | picks (x :: xs) = (x, xs) :: List.map (fn (y, ys) => (y, x :: ys)) (picks xs)

  (* all binary resolvents of two clauses without common variables *)
  fun resolveTwo c1 c2 =
    List.concat (List.map (fn (l1, rest1) =>
      List.mapPartial (fn (l2, rest2) =>
        let val mgu = case (l1, l2) of
                        (Not _, Not _) => NONE
                      | (Not a, b) => unifyAtoms a b
                      | (a, Not b) => unifyAtoms a b
                      | _ => NONE
        in Option.map (fn s => applySubstClause s (rest1 @ rest2)) mgu end)
      (picks c2)) (picks c1))

  (* the subterms of a term that are not variables, each with a function that
     puts another term in its place *)
  fun holes (Rewrite.Var _) = []
    | holes (t as Rewrite.App (f, args)) =
        (t, fn u => u)
        :: List.map (fn (u, put) => (u, fn v => Rewrite.App (f, put v))) (holesIn args)
  and holesIn [] = []
    | holesIn (t :: ts) =
        List.map (fn (u, put) => (u, fn v => put v :: ts)) (holes t)
        @ List.map (fn (u, put) => (u, fn v => t :: put v)) (holesIn ts)

  fun holesLit (Pred (p, args)) =
        List.map (fn (u, put) => (u, fn v => Pred (p, put v))) (holesIn args)
    | holesLit (Eq (t1, t2)) =
        List.map (fn (u, put) => (u, fn v => Eq (put v, t2))) (holes t1)
        @ List.map (fn (u, put) => (u, fn v => Eq (t1, put v))) (holes t2)
    | holesLit (Not l) =
        List.map (fn (u, put) => (u, fn v => Not (put v))) (holesLit l)
    | holesLit _ = []

  (* paramodulation: replace equals by equals in c2 with the equations of c1 *)
  fun paramodulate c1 c2 =
    let
      fun use rest1 (l, r) =
        List.concat (List.map (fn (l2, rest2) =>
          List.mapPartial (fn (u, put) =>
            Option.map (fn s => applySubstClause s (put r :: rest1 @ rest2))
              (Rewrite.unify l u))
          (holesLit l2)) (picks c2))
    in
      List.concat (List.map (fn (Eq (t1, t2), rest1) =>
                                   use rest1 (t1, t2) @ use rest1 (t2, t1)
                              | _ => [])
        (picks c1))
    end

  (* factors: two literals of the same sign made equal *)
  fun factor c =
    let
      fun mgus (Not a, Not b) = mgus (a, b)
        | mgus (Eq (s1, t1), Eq (s2, t2)) =
            List.mapPartial (fn x => x)
              [unifyArgs [s1, t1] [s2, t2], unifyArgs [s1, t1] [t2, s2]]
        | mgus (a, b) = (case unifyAtoms a b of SOME s => [s] | NONE => [])
      fun go [] = []
        | go (l :: ls) =
            List.concat (List.map (fn m => mgus (l, m)) ls) @ go ls
    in List.map (fn s => applySubstClause s c) (go c) end

  (* equality resolution: drop ~(s = t) by unifying s and t *)
  fun resolveEq c =
    List.mapPartial (fn (Not (Eq (t1, t2)), rest) =>
                           Option.map (fn s => applySubstClause s rest)
                             (Rewrite.unify t1 t2)
                      | _ => NONE)
      (picks c)

  (* the set of clauses met so far *)
  datatype clauses = Empty | Node of clauses * form list * clauses

  fun insertClause c Empty = SOME (Node (Empty, c, Empty))
    | insertClause c (Node (l, d, r)) =
        (case cmpClause (c, d) of
           EQUAL => NONE
         | LESS => Option.map (fn l' => Node (l', d, r)) (insertClause c l)
         | GREATER => Option.map (fn r' => Node (l, d, r')) (insertClause c r))

  (* The number of symbols in a clause. Once over `limit` the count stops, as a
     unifier can stand for exponentially large terms. *)
  fun clauseSize limit c =
    let
      fun term (t, n) =
        if n > limit then n
        else case t of
               Rewrite.Var _ => n + 1
             | Rewrite.App (_, args) => List.foldl term (n + 1) args
      fun lit (l, n) =
        case l of
          Pred (_, args) => List.foldl term (n + 1) args
        | Eq (t1, t2) => term (t2, term (t1, n + 1))
        | Not l' => lit (l', n)
        | _ => n + 1
    in List.foldl lit 0 c end

  (* the number of clauses toCNF makes of a formula in NNF; a real, as it can be
     exponential in the size of the formula *)
  fun clauseCount (And (f1, f2)) = clauseCount f1 + clauseCount f2
    | clauseCount (Or (f1, f2)) = clauseCount f1 * clauseCount f2
    | clauseCount _ = 1.0

  (* The resolution procedure. Of the clauses waiting, the smallest (then the
     oldest) is combined with itself and with all clauses combined before. Every
     initial clause and every inference counts as one step, a large one as
     more. A clause far larger than the initial ones is dropped; the search is
     then incomplete, and running out of clauses no longer means Refuted. *)
  fun resolution maxSteps f =
    let
      fun stripAll (All (_, f1)) = stripAll f1
        | stripAll f1 = f1
      val matrix = stripAll (skolemize (Not (close f)))

      exception Proved
      exception OutOfSteps
      val limit = budget maxSteps
      val steps = ref 0
      fun tick () =
        if !steps >= limit then raise OutOfSteps else steps := !steps + 1

      fun enqueue (n, c) [] = [(n, c)]
        | enqueue (n, c) ((m, d) :: rest) =
            if n < m then (n, c) :: (m, d) :: rest
            else (m, d) :: enqueue (n, c) rest

      val dropped = ref false
      fun add sizeLimit (raw, (seen, waiting)) =
        let val size = clauseSize sizeLimit raw
        in
          tick ();
          if size > sizeLimit then (dropped := true; (seen, waiting))
          else
            ( steps := !steps + size div 50
            ; case simplifyClauseOpt raw of
                NONE => (seen, waiting)
              | SOME [] => raise Proved
              | SOME c =>
                  (case insertClause c seen of
                     NONE => (seen, waiting)
                   | SOME seen' =>
                       (seen', enqueue (clauseSize sizeLimit c, c) waiting)) )
        end

      fun rename c =
        List.map (mapLit (fn t =>
          Rewrite.apply (List.map (fn x => (x, Rewrite.Var ("y" ^ x)))
                                  (termFreeVars t)) t)) c

      fun loop _ _ (_, []) = if !dropped then Unknown else Refuted
        | loop sizeLimit active (seen, (_, c) :: waiting) =
            let
              val active' = rename c :: active
              val add = add sizeLimit
              val st = List.foldl add (seen, waiting) (factor c @ resolveEq c)
              fun combine (d, st) =
                List.foldl add st
                  (resolveTwo c d @ paramodulate c d @ paramodulate d c)
            in loop sizeLimit active' (List.foldl combine st active') end
    in
      (if clauseCount matrix > real limit then Unknown
       else
         let
           val clauses = toCNF matrix
           val largest = List.foldl Int.max 0
                           (List.map (clauseSize 100000000) clauses)
           val sizeLimit = 1000 + 4 * largest
         in loop sizeLimit [] (List.foldl (add sizeLimit) (Empty, []) clauses) end)
      handle Proved => Valid | OutOfSteps => Unknown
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
