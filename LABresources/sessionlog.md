# Session log: colouring puzzles in coherent logic (2026-12-04)

Experiments done together with Claude Code (Claude Opus 5.5) on
`recreational.in`, `hdn.in` and a new `recreational2.in`.

## 1. Solving the recreational puzzle

Given the TPTP problem (three colours r, g, b, mutually exclusive;
`r_2_g`, `g_1_b`, `b_1_r`; every element coloured; `s` serial; conjecture
`goal`), the axioms turned out to be inconsistent, so `goal` follows
ex falso.

- Lemma: no element is r. If r(x), x -> y -> z -> u, then g(z) by r_2_g;
  r(y) gives g(u) and b(u) (not_bg); g(y) gives b(z) (not_bg);
  b(y) gives r(z) (not_rg).
- Then g(a) gives b, then r (lemma); b(a) gives r (lemma).
- The rules force the period-4 pattern r ? g b, and no colour fits `?`.

## 2. Redundant axiom

`not_rb` is not needed: only `not_bg` and `not_rg` close branches.
This agrees with the "not used" output of `cl.pl`.

## 3. A variation in which all axioms are needed: `recreational2.in`

A brute-force search (path colourings as a finite automaton over windows
of colour sets) showed that no set of up to five rules of the form
"colour X at i forces colour Y at i+d" makes all three exclusion axioms
necessary. With disjunctive conclusions, minimal theories exist; the
smallest have four rules, two of them disjunctive and at least one with
a self-loop. Chosen variation:

    r_1_r  : r(X),s(X,Y) => r(Y)
    r_1_bg : r(X),s(X,Y) => b(Y) ; g(Y)
    g_2_br : g(X),s(X,Y),s(Y,Z) => b(Z) ; r(Z)
    b_1_gr : b(X),s(X,Y) => g(Y) ; r(Y)

r is impossible (needs not_rg and not_rb), then g is impossible (needs
not_bg), then b leads to g. Minimality was verified by brute force
(dropping any axiom gives a model); `cl.pl` reports no unused axioms, and
the generated `recreational2.v` compiles with `coqc`.

## 4. Proof scripts in the format of `tacticsCL.tex`

Proof scripts for hdn, recreational and recreational2 were written with
the tactics `assume`, `goal`, `construct`, `infer`, `case`,
`lookup ...`, structured as lemmas (no_r, no_g) plus a main theorem;
see `proofscripts.txt`. `check_scripts.py` checks them step by step:
it follows the paper's context management (save the context at a
disjunctive `infer`, restore it for each `case`), turns every `infer`
step into a `cl.pl` problem "context => step", and checks `lookup` steps
syntactically.

Observation: with inconsistent theories, step checking is vacuous. Every
context is inconsistent, so any step (even a wrong one) is provable ex
falso using `serial`. A first workaround was to drop `serial` from the
step checks.

## 5. Consistent versions with goAl

To avoid inconsistent theories, every `fAlse` (and the conjecture `goal`)
was replaced by a fresh atom `goAl`. Consequences:

- In the `.in` files the clashes now conclude `goAl`, and a bridge axiom
  `goAl => goal` tells `cl.pl` that goAl is the conjecture. It must come
  first, because `cl.pl` tries axioms in order and checks only `fAlse`
  eagerly; with the bridge last, `serial` fires forever.
  All three problems are proved by `cl.pl` and the generated `.v` files
  compile with `coqc`. Axiom usage is unchanged (`not_rb` still unused
  in recreational, all axioms used in hdn and recreational2).
- In the proof scripts, branches close with `infer (goAl)` followed by
  `lookup goal`. Lemma-level steps that discarded a disjunct via a lemma
  (e.g. `infer (b(C))` in recreational2/no_g) are no longer valid, since
  the lemma now yields goAl rather than falsity; they became explicit
  case splits.
- The checker now uses the full theory including `serial`. All 50 infer
  steps and 23 lookups pass. Mutation tests: a wrong colour and the old
  lemma-level step are rejected (cl.pl does not terminate, caught by a
  timeout); an early `infer (goAl)` that does follow in one extra step
  is correctly accepted.

## Files

- `hdn.in`, `recreational.in`, `recreational2.in`: goAl versions.
- `proofscripts.txt`: proof scripts in the tactic language of the paper.
- `check_scripts.py`: step checker (`python3 check_scripts.py [file]`).
