# Plan: certified Arjun

Goal: Arjun writes a proof that its output has the same (projected) model count as its input, for Ganak's normal
counting, and for `--compile` also that its definitions (Skolem functions) are right. A small checker, proven correct in
Lean, reads CNF + output + proof. Arjun, CryptoMiniSat, CaDiCaL, SBVA and CadiBack are then not trusted.

Ganak's own part is done for `--arjun 0`: `ganak --certify`, see `plan-certify.md` there. This closes the gap in front of it.

## What must be proved

Input F(X,Y), X the projection set. Output G(X,Z), Z a subset of Y, and with `--compile` a function f_y(X,Z) for
each y in Y-Z.

### `--compile`

| | Claim | How |
|---|---|---|
| Forward | F ⇒ ∃Z. G | LRAT: BVE resolvents, units, equivalences, vivified clauses are all implied. Deletions are free. Autarky needs a witness that does not touch X |
| Backward | G ∧ (y = f_y) ⇒ F | LRAT, one lemma per clause of F with a defined variable |
| Extension | vars Ganak branches on outside X are functions of X | Padoa proof; first version: no extension |

With Ganak's proof that the circuit is equivalent to G, the circuit has the projected models of F, and the
definitions extend each of its models to one of F.

### Normal counting

State: clauses F, sets S ⊆ O, number k. Every variable of O is a function of S in F. Invariant:
count of the input = 2^k * (number of models of F projected on O).

| Rule | Check | Used for |
|---|---|---|
| derive a clause | LRAT | most of CMS, cubes of cover-drop |
| add clauses with a witness | the witness changes no variable of O | autarky |
| new variable with a definition | variable is fresh | SBVA: with `preserve_model_cnt` it is an AND gate |
| drop clauses | functions for variables outside O, LRAT that they and the rest imply the dropped ones | BVE, sparsification, cover-drop |
| drop x from S | Padoa: two models that agree on S-x agree on x | minimize, gates |
| add x to O | Padoa: two models that agree on S agree on x | extend |
| drop x from O-S | none | BVE of such a variable |
| remove x from S and O, k+1 | x is in no clause | empties |

- The Padoa steps come in an order, each relative to what is left. Otherwise x could be removed because of y, and y because
  of x.
- A clause can only be dropped with a proof from the clauses that stay, never from lemmas that were derived from it.
- Later, weights: merge equivalent variables (product), units, zero weights, w(x)+w(-x) for empties.

## Format

**Decided: our own, LRAT steps plus the rules above, in Ganak's Lean checker.**

- Not [QRAT](https://www.cs.cmu.edu/~mheule/publications/qrat.pdf): with one inner ∃ block its existential rule is RAT with
  a restricted pivot, which the rules above cover. Its universal rules keep the truth value, not the count: X={x}, F=(x)
  goes from 1 model to 0. No rule changes the projection set.
- Not [VeriPB](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CP.2026.43) as the native format, although its
  counting extension is the closest. `preserved_rm` needs an explicit constraint C with v ↔ C, the backward pass only has a
  Padoa refutation. The paper has no multiplier, weights or Skolem functions. Maybe an exporter later, as an outside judge.

## The backward proof comes afterwards

It need not be logged while Arjun runs: a separate CaDiCaL call proves it at the end, with LRAT. So a pass that only
deletes clauses (oracle-sparsify) needs no proof logging at all.

Measured with `ganak --compile --compilecheckthorough 1`, which checks the same claim without a proof, on 50 CNFs of
MC2023 track 3 and MC2024 tracks 1 and 3, 60 s, 16 at a time:

- 30 finished the check, all passed, each in under 4 s
- 15 of these had clauses to check: 112,559, 91% of them by propagation alone
- 17 were still in Arjun at the limit, `mc2024_track3_092` was past it but did not finish the check
- `mc2024_track3_152` and `mc2024_track3_164` crashed: `searcher.cpp:2083`, `var_data[l.var()].reason == PropBy()`

## The forward proof, by proving every clause again

Measured (1a): CaDiCaL proves each clause of G from F, negated as assumptions, shortest first, and writes LRAT. The 33 of the
CNFs above where Arjun finishes with `--compile`, without autarky and extension:

- 32 are done in 2.1 s together, with 15 MB of LRAT. Of their 110,524 clauses 65% are in F already, 34% follow by
  propagation, 1.4% (1,562) need search. No clause was not implied.
- `mc2024_track1_124` (499k clauses, G has 200k) is not done after 50 s, 75k clauses are left. Arjun takes 10 s.
- CaDiCaL's variable elimination has to be off: it restored the eliminated clauses for almost every query.
- Definitions y = constant and y = literal are not implied by F. Ganak's `--arjundebugcnf` writes them as clauses. They belong
  to the backward proof, G must be given without them.

Not covered: CNFs where Arjun itself takes long, the most likely ones with a hard backbone.

## CryptoMiniSat with proofs on

It writes LRUP, but these are missing or switched off:

| Part | Now |
|---|---|
| oracle-vivif, oracle-sparsify | assert that proofs are off |
| CadiBack (backbone) | no proof of its units and binaries, the `backbone` token is skipped. It is incremental CaDiCaL underneath, whose proof tracer gives the clause of each failed query, so it can hand them over |
| adding redundant clauses | asserts |
| renumbering | skipped |
| `occ-lit-rem` | skipped, marked as broken |

## Steps

Status: `[todo]`, `[wip]`, `[done]`. Each step ends with the fuzzers passing and a commit. Off by default, Arjun must not get slower.

1. `[wip]` **`--compile`, Arjun as a black box.** No autarky, extension or weights, CMS unchanged.
   - `[done]` 1a. Measure the forward proof: CaDiCaL can prove each clause of G from F again, see above.
   - `[todo]` 1b. CaDiCaL writes LRAT for both directions.
   - `[todo]` 1c. Lean: the rules, their composition with the circuit's proof, and the checker.
   - `[todo]` 1d. `--certify` with Arjun on, fuzzing, damaged proofs are rejected.
2. `[todo]` Autarky (witness) and extension (Padoa) with `--compile`.
3. `[todo]` Normal counting: minimize and empties, then SBVA and cover-drop.
4. `[todo]` Proof logging, where proving again is too slow:
   - `[todo]` CadiBack: units, binaries and equivalences with their LRAT steps, for CMS to add to its proof. The clauses with
     its activation variables must not leave it.
   - `[todo]` CMS, then the oracle's vivification.
5. `[todo]` Weights.

## Risks

- Proving backbone and vivified clauses again may be as hard as finding them, on CNFs harder than those of 1a. Step 4 is the fallback.
- Large CNFs: one CaDiCaL query per clause is too slow for `mc2024_track1_124`. Most need only propagation, which can be done without a solver.
- LRAT of the definitions can be large, if the AIGs are.
