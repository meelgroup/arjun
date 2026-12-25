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
| Projection | X can be made smaller or larger first: what changes is a function of the rest | Padoa proof; first version: X stays |

With Ganak's proof that the circuit is equivalent to G, the circuit has the projected models of F, and the
definitions extend each of its models to one of F.

### Counting, and changes of the projection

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
| remove x from S and O, k+1 | x, with those equivalent to it, can be flipped in each model, by LRAT. In no clause: nothing to show | empties |

- The Padoa steps of one change are all relative to the smaller set. Otherwise x could be removed because of y, and y because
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
  Padoa refutation. The paper has no multiplier, weights or Skolem functions. But we want a converter to it, step 6.

The format is in `spec-certify.md`. The only checker is the one in Lean, `certify --arjun` in `../ganak/lean`: no second one
in C or Python to maintain. It shows how far it is and where the time goes, and says in which part and on which line a
proof is wrong. A converter to VeriPB (step 6) gives a second opinion from a checker that is not ours.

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

Measured (1b, 1c): `arjun --certify`, both directions, with our own propagator first and CaDiCaL for the rest, on the same 33:

- All are proved, and accepted by the Lean checker. 27 need under 2 s for the proof, the longest are `mc2024_track3_152`
  and `mc2024_track3_092` with 39 s and 35 s, nearly all of it in the backward direction. All 33 together take 101 s.
- `mc2024_track1_124` now takes 10 s, 9 s of it forward: 146,339 clauses by propagation, 1,569 by search.
- The largest proof has 43 MB. Reading and checking takes at most 1.2 s, for each of the 33.
- A definition y = literal is only a function that works, not an equivalence that F implies. Only an X variable that was
  replaced by a literal is equivalent to it.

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
   - `[done]` 1b. `arjun --certify` writes LRAT for both directions.
   - `[done]` 1c. Lean: the rules and the checker, `certify --arjun`. Fuzzing with `../count_fuzzer/fuzz.py --preprocess-only`,
     also with damaged proofs. `--proof`: only the proofs, on every test, otherwise on 20% of them.
   - `[wip]` 1d. `ganak --compile --certify` with Arjun on: the proof is composed with the circuit's, for one theorem about
     the count of the input and the definitions. Works: `standalone_certify()` gives Ganak the output, the equivalent
     variables and the definitions as they are in the proof, Ganak's proof uses them, and `compiled` in Lean combines the two.
     4,727 fuzzer tests passed. Left: Ganak's side is on a branch of its own, to merge once its certificates have settled.
2. `[done]` Autarky with `--compile`.
   - `[done]` Autarky, `arjun --certify --autarky 1`. No witness rule needed: it sets no variable of X, and F still implies the
     clauses that it does not satisfy. Its values are definitions y = constant. Fuzzed: 456 proofs with autarkies.
   - `[done]` In `ganak --compile --certify`: `standalone_certify()` says which clauses are satisfied, Ganak leaves them out.
3. `[wip]` Minimization, free variables and extension of the independent support, for counting and for circuits.
   - `[done]` `arjun --certify`. One rule for a new projection, smaller or larger, with one refutation per variable over two
     copies of the CNF, and one for free variables. All variables are shown from the smaller set at once, so no order is
     needed. In Lean: `Certified.count`. `--backward 0` and `--extend 0` switch them off.
   - `[done]` Extension in `ganak --compile --certify`. The ORs of the circuit are checked on the extended projection, that no
     model is missing on the original one, and the extension's proof joins the two: `checkExt_ok` in Lean. So Ganak's proof did
     not have to change.
   - `[todo]` When Ganak calls it to count.
   - `[todo]` Minimization with `ganak --compile`: it does not minimize, as it promises that each variable of the projection is in
     the circuit, for conditioning and weights. To decide. The dropped variables would only have definitions, which the proof
     has already. A free variable needs both values in the circuit, where the proof now has a constant and a factor of 2.
   - `[wip]` Speed. The proofs are made in rounds, first by propagation, then with more and more conflicts, as many are easy once
     others are there: `mc2024_track1_140` went from over 50 s to 0.4 s. Of 19 competition CNFs 12 are certified in 50 s, the
     others do not get through Arjun's own passes in that time. Slowest part left: the backward direction of `mc2024_track3_152`,
     9 s for the 74k clauses of eliminated variables, by propagation.
   - `[done]` Minimization logs, too, until it doubles the CNF. The units and equivalences it finds are derived once in each copy,
     then a variable dropped for one of them follows by propagation. `mc2024_track1_124`, where it drops 193k variables, did not
     finish before. Now the proof takes 20 s, with no search for them, and the checker 4 s. The variables that the backward
     pass drops are still searched for. The log changes what CMS does: on 51 CNFs minimization took 111 s instead of 95 s.
   - `[todo]` SBVA and cover-drop.
4. `[wip]` Proof logging: each pass writes why its step is right, searching for it again is only the fallback. No cost when off.
   - `[done]` CMS writes the chain of each clause that it adds: XLRUP, with weakened and restored clauses.
   - `[done]` Why a clause may be removed, for the backward direction: `set_xlrup_del_reasons()` of CMS, `--xlrup 3`. A deletion has
     the IDs that imply the clause, and says if it was redundant, weakened, or the equivalence of a replaced variable. Read
     from the end, the log gives back the input, starting from the output, the weakened clauses and the equivalences.
     No search is needed to read it: each removed clause has all its IDs, in the order of LRAT, though some can be useless.
   - `[done]` Arjun reads that log in `certify.cpp` (`cms_log.cpp`) instead of proving again. Logs can be huge, so nothing keeps
     them in memory: binary, streamed to a file next to the proof (`/tmp` is often in memory), then mapped and read from the
     end, a few bytes in memory for each ID. What has no reason, or a wrong one, is searched for: the log cannot make a wrong proof.
   - `[done]` Variable elimination: the clauses of y follow from its definition and the resolvents. In the order of the log, by
     propagation, with a step for each case of the definition, and with only the definitions of the clause's variables.
     Before, a query had 4 conflicts but 50,000 propagations, through all definitions. Rewritten AIGs are no problem.
     CMS logs the resolvents of each clause when it eliminates y (`w` lines), so only those and the definition are looked at.
     Not logged: resolvents that others imply (gates, tautologies through binaries). Those clauses still need all clauses.
   - `[done]` Clauses that CMS had at the end but Arjun dropped later are derived when a reason has them. They were missing
     before, and most searches of `mc2024_track3_092` came from that. It has 148 instead of 335, the log takes 2.7 s, not 6.8 s.
   - `[done]` Oracle: a vivified clause follows from the shorter one, no chain is needed. For sparsification it logs what it learns,
     as `l` lines, and each removed clause has its IDs. Arjun only derives the learnt clauses that a removal needs.
     Of the 135,517 removals of `mc2024_track3_152`, 4 are still searched for: clauses of eliminated variables.
   - `[done]` `ganak --compile --certify` lets Arjun log too.
   - `[done]` Smaller proofs. The steps of each part go to a file next to the proof, and only those that its last line needs are
     copied from there. For a removed clause with a long chain, first see if it follows by propagation from what is there already:
     750 such chains were most of the proof of `g24_021`. `mc2024_track3_092` 22.1 MB -> 14.8 MB, `mc2024_track3_152` 21.2 -> 15.5,
     `g24_021` 5.7 -> 1.3.
   - `[done]` CadiBack hands over every step of CaDiCaL, CMS puts them in its log as `l` lines. Each unit, binary and equivalence of
     the backbone has its ID.
   - `[done]` What oracle-vivif derives has its IDs, too: nothing in the log is without a reason now (900 random CNFs, all passes).
   - `[done]` Arjun reads the log for the forward direction, too. It marks what the hard clauses of the output need, from the end of
     the last log to the input, then replays that. Of 12 random 3-SAT CNFs with 275-550 variables, 11 finish and need no search
     now, before it was up to 338 clauses. Those with many backbone literals: 0.1-0.5 s to prove the output instead of 0.5-2.3 s.
     The hardest one: 1.8 s instead of 2 s. The last CNF is still in Puura after 76 s.
   - `[done]` The output is looked up in the logs of minimization and of Puura, also under the names of eliminated variables that are
     equal to one of the output: no search is left for it in `mc2024_track1_105`, `mc2024_track1_172` (before: 54, 58 clauses).
   - `[done]` For debugging: CMS with `SLOW_DEBUG` checks each step as it writes it (`frat_check.h`), so it stops in the pass that is
     wrong. It is not a checker of proofs, that is Lean. It found an error in `occ-rem-with-orgates` that changed the count.
     Arjun with `VERBOSE_DEBUG` prints what it does not find in the logs, and what is near.
   - `[todo]` `develop` of CMS has no such log: Arjun then searches, as before. Release CadiBack, then CMS first.

| Input clauses, backward | Before | Cases of the definitions, no log | With the log |
|---|---|---|---|
| `mc2024_track3_092` | 38.7 s, 4,908 searched | 19.3 s, 397 | 2.4 s, 0 |
| `mc2024_track3_152` | 46.2 s, 4,444 searched | 43.5 s, 1,030 | 4.8 s, 53 (16.4 s, 4,319 before Oracle had its own) |

5. `[done]` Weights, with `ganak --compile`: the circuit has all models, whatever the weights are, so neither proof changes. The
   checker reads the weights from the CNF and goes over the certified circuit once more, with exact numbers, rational or complex.
   In Lean: `Compiled.weight`. Not for `arjun --certify` or a count with no circuit, and not for floating point.
6. `[wip]` Converter from our proof to VeriPB, if feasible, so that there is a separate checker that is not ours:
   - `[done]` `scripts/certify_to_veripb.py`, for VeriPB 3. It shows that input and output are equienumerable on the projection:
     LRAT steps are RUP steps, the variables of `n` lines are reifications.
   - `[done]` Dropping the input's clauses: one strengthening step sets all defined variables to their definitions, then each
     clause is implied. One witness for each clause would be quadratic.
   - `[todo]` Changes of the projection are left out, the converter says so: `preserved_rm` needs a formula for the variable, the
     proof only has a refutation. So VeriPB's proof is about the projection after the changes of the input. Weights and the
     definitions are not in it either.
   - `[done]` `lit` tests, and `../count_fuzzer` checks the converted proofs, too. Large ones, with hints for the deletions:

| Proof | Steps | VeriPB, no hints for deletions | VeriPB | Lean |
|---|---|---|---|---|
| `mc2024_track3_092` | 139,366 | 19.2 s | 3.5 s | 0.45 s |
| `mc2024_track3_152` | 89,110 | > 45 s | 2.9 s | 0.40 s |

## Tests

- `tests/certify`: `lit` tests, ctest `test-certify`. Small CNFs, one for each part, and wrong proofs. They need the checker:
  `-DCERTIFY_EXECUTABLE=.../certify`, by default the one in `../ganak/lean`. Without it, only writing the proofs is tested.
  `-DVERIPB_EXECUTABLE=.../veripb` for the converted ones, version 3. For the fuzzer: the environment variable `VERIPB`.
- `lean/Certify/Test.lean` in Ganak: unit tests of the checker, run by `lake build`. Also that no axioms were added.
- `../count_fuzzer/fuzz.py --preprocess-only --proof`.

## Risks

- Proving backbone and vivified clauses again may be as hard as finding them, on CNFs harder than those of 1a. Step 4 is the fallback.
- The backward direction can need much search: without the log of CMS and Oracle, many clauses do.
- VeriPB may be too slow for the large proofs. The converter is then only for small ones.
- LRAT of the definitions can be large, if the AIGs are.
