# sml-fol

[![CI](https://github.com/sjqtentacles/sml-fol/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-fol/actions/workflows/ci.yml)

A **first-order logic** library in pure Standard ML: parser, pretty-printer,
capture-avoiding substitution, Skolemization, and two independent validity
provers — analytic tableaux and resolution refutation, both with equality —
that must not contradict each other on any input.

Terms reuse the `Rewrite.term` type from the vendored
[`sml-rewrite`](https://github.com/sjqtentacles/sml-rewrite) library, giving
access to Robinson unification with occurs-check and simultaneous substitution
for free.

No FFI, no threads, no clock, no randomness: deterministic and byte-identical
under **MLton** and **Poly/ML**.

## Types

```sml
type term = Rewrite.term   (* Var of string | App of string * term list *)

datatype form =
    Pred of string * term list   (* P(t, ...) *)
  | Eq   of term * term          (* t = s     *)
  | Not  of form
  | And  of form * form
  | Or   of form * form
  | Imp  of form * form          (* -> *)
  | Iff  of form * form          (* <-> *)
  | All  of string * form        (* all x. F *)
  | Ex   of string * form        (* ex  x. F *)
  | Top                          (* true  *)
  | Bot                          (* false *)

datatype result = Valid | Refuted | Unknown
```

## Concrete syntax

Loosest to tightest binding:

| Syntax        | Meaning              |
|---------------|----------------------|
| `<->`         | biconditional (IFF)  |
| `->`          | implication (right-assoc) |
| `\|`          | disjunction          |
| `&`           | conjunction          |
| `~`           | negation (prefix)    |
| `all x. F`    | universal quantifier |
| `ex  x. F`    | existential quantifier |
| `P(t,...)`    | predicate application |
| `t = s`       | equality             |
| `true`/`false`| top / bottom         |

A bare name that starts with a lower-case letter is a variable, any other bare
name is a constant; `c()` is a constant whatever its case. `f(x,y)` is a function
application.

The provers read a free variable as an arbitrary individual: `P(x) -> P(y)` is
not valid, `(all x. P(x)) -> P(y)` is. `=` is true equality, and the domain is
never empty. Both stop with `Unknown` once their step cap is used up; the cap is
`maxSteps`, but at least `defaultCap` (10000) unless `maxSteps` is negative.

## API

```sml
structure Fol : sig
  type term = Rewrite.term
  datatype form = Pred of string * term list | Eq of term * term
    | Not of form | And of form * form | Or of form * form
    | Imp of form * form | Iff of form * form
    | All of string * form | Ex of string * form | Top | Bot
  datatype result = Valid | Refuted | Unknown
  exception Parse of string

  (* Parsing / printing *)
  val parse      : string -> form
  val parseTerm  : string -> term
  val pretty     : form   -> string
  val prettyTerm : term   -> string
  val freeVars   : form   -> string list   (* sorted, de-duplicated *)

  (* Capture-avoiding substitution *)
  val substForm  : string -> term -> form -> form

  (* Normal forms *)
  val toNNF     : form -> form
  val toPrenex  : form -> form
  val skolemize : form -> form
  val toCNF     : form -> form list list   (* raises if quantifiers present *)

  (* Provers *)
  val tableaux   : int -> form -> result
  val resolution : int -> form -> result
  val defaultCap : int
  val isValid    : form -> result
end
```

## Example

```sml
val f = Fol.parse "ex x. (D(x) -> (all y. D(y)))"
val true = Fol.pretty f = "ex x. D(x) -> all y. D(y)"

val Valid = Fol.isValid f   (* Drinker paradox *)

val sk = Fol.skolemize (Fol.parse "all x. ex y. R(x,y)")
val true = Fol.pretty sk = "all x. R(x,_sk0(x))"
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
------------------------------------------------------------
1. Parsing and pretty-printing
------------------------------------------------------------
  parse/pretty: P(a) | ~P(a)
    -> P(a) | ~P(a)
  parse/pretty: all x. ex y. R(x,y)
    -> all x. ex y. R(x,y)
  parse/pretty: (P(x) -> Q(x)) -> (~Q(x) -> ~P(x))
    -> (P(x) -> Q(x)) -> ~Q(x) -> ~P(x)
  parse/pretty: all x. all y. x = y -> y = x
    -> all x. all y. x = y -> y = x
------------------------------------------------------------
2. Free variables
------------------------------------------------------------
  freeVars(P(x,y)) = [x,y]
  freeVars(all x. P(x,y)) = [y]
  freeVars(ex y. P(x,y)) = [x]
  freeVars(all x. all y. R(x,y)) = []
------------------------------------------------------------
3. NNF and prenex normal form
------------------------------------------------------------
  NNF    of [~(P(x) & Q(x))]: ~P(x) | ~Q(x)
  Prenex of [~(P(x) & Q(x))]: ~P(x) | ~Q(x)
  NNF    of [~(all x. P(x))]: ex x. ~P(x)
  Prenex of [~(all x. P(x))]: ex x. ~P(x)
  NNF    of [P(x) -> Q(x)]: ~P(x) | Q(x)
  Prenex of [P(x) -> Q(x)]: ~P(x) | Q(x)
  NNF    of [(all x. P(x)) & Q(b)]: (all x. P(x)) & Q(b)
  Prenex of [(all x. P(x)) & Q(b)]: all x. P(x) & Q(b)
------------------------------------------------------------
4. Skolemization
------------------------------------------------------------
  skolemize [ex x. P(x)]: P(_sk0)
  skolemize [all x. ex y. R(x,y)]: all x. R(x,_sk0(x))
  skolemize [ex x. ex y. R(x,y)]: R(_sk0,_sk1)
  skolemize [all x. all y. ex z. R(x,y,z)]: all x. all y. R(x,y,_sk0(x,y))
------------------------------------------------------------
5. isValid: tautologies and non-theorems
------------------------------------------------------------
  Valid [law of excluded middle]: P(a) | ~P(a)
  Refuted [contradiction]: P(a) & ~P(a)
  Valid [contraposition]: (P(a) -> Q(a)) -> (~Q(a) -> ~P(a))
  Valid [all-elim]: (all x. P(x)) -> P(a)
  Valid [ex-intro]: P(a) -> (ex x. P(x))
  Valid [Drinker paradox]: ex x. (D(x) -> (all y. D(y)))
  Refuted [all-ex NOT ex-all]: (all y. (ex x. R(x,y))) -> (ex x. (all y. R(x,y)))
------------------------------------------------------------
6. Tableaux prover detail: Drinker paradox
------------------------------------------------------------
  Formula : ex x. D(x) -> (all y. D(y))
  Tableaux: Valid
  Resolut.: Valid
------------------------------------------------------------
Done.
------------------------------------------------------------
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-fol
smlpkg sync
```

`sml-fol` vendors `sml-rewrite` under `lib/github.com/sjqtentacles/sml-rewrite/`
(a byte-identical copy of the upstream library). Reference
`lib/github.com/sjqtentacles/sml-fol/fol.mlb` from your own `.mlb`
(MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                      smlpkg manifest (requires sml-rewrite)
Makefile                                     MLton + Poly/ML targets
.github/workflows/ci.yml                     CI: MLton + Poly/ML
lib/github.com/sjqtentacles/
  sml-fol/  fol.sig fol.sml sources.mlb fol.mlb listmergesort.sml
  sml-rewrite/  vendored term-rewriting library
examples/
  demo.sml      parser, Skolemizer, isValid corpus, Drinker paradox
test/
  harness.sml / test.sml                     191 reference checks
  entry.sml / main.sml
tools/polybuild                              Poly/ML build wrapper
```

## Tests

191 deterministic checks across 24 sections:

- **Term round-trip** (6): parsing and pretty-printing of variables, constants, and nested function applications.
- **Formula round-trip** (12): all connectives, quantifiers, equality.
- **Free variables** (5): extraction with binder scoping.
- **Capture-avoiding substitution** (4): primed renaming scheme prevents variable capture.
- **NNF** (8): negation normal form — double negation, De Morgan laws, quantifier duality.
- **Prenex** (3): quantifier extraction to prefix.
- **Skolemization** (4): reference vectors — Skolem constants and functions, nested quantifiers.
- **CNF** (5): distribution over unit, binary, and compound clauses.
- **Tableau propositional** (6): law of excluded middle, contraposition, top/bot.
- **Tableau FOL** (7): all-elim, ex-intro, Barbara syllogism, equality reflexivity, Drinker paradox, ex-all direction, Refuted for invalid direction.
- **Resolution propositional** (6): same corpus as tableau.
- **Resolution FOL** (6): all FOL validity corpus.
- **Engine agreement** (10): both provers agree on a 10-formula corpus.
- **isValid** (3): convenience wrapper.
- **Clause literals** (10): `true`, `false` and `t = t` in clauses.
- **Renaming apart** (9): quantifiers pulled out without capture, `freeVars`.
- **Unifier of argument lists** (4): repeated variables.
- **Free variables** in goals (10): read as universal.
- **Equality** (24): symmetry, transitivity, congruence, non-theorems.
- **Tableau instances** (6): compound terms, universals found late.
- **Step cap** (16): bounds all branches together; small values still prove what they used to.
- **Generated names** (7): kept apart from the input's.
- **Lower-case constants** (10): `c()` round-trips; `parseTerm` rejects trailing input.
- **Saturation** (10): resolution stops on non-theorems, at its cap and on exploding terms.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
