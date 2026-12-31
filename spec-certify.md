# Proof format of `--certify`

A proof that Arjun's output G and its definitions have the projected models of the input F(X,Y), X the variables of `c p show`:

- F ⇒ G. So each model of F gives one of G, with the same X.
- G and the definitions ⇒ F. So each model of G gives one of F, with the same X.

G is over the variables of F. A defined variable is not in X and not in G.

Text: `arjun 1`, then one line each, in this order. Variables 1..n and the clauses 1..m are those of the CNF, in the order of the file.

| Line | Meaning |
|---|---|
| `q`, `f`, `e` | any number of times, before all others: changes of the projection of F, see below |
| `ID LITS 0 HINTS 0` | LRAT step: LITS, by unit propagation over the clauses in HINTS, in that order |
| `o K IDS` | once, K IDs: G is the clauses with these IDs. The clauses before are gone, G's are now 1, 2, .. |
| `n LITS 0` | new variable N, one more than the largest so far: the AND of LITS (true if there are none). Adds the clauses `-N LIT` for each of them, then `N` or not all of them |
| `d V LIT 0` | V := LIT. V is a variable of F that is not in X, not in G, and was not used in an `n` or `d` before. Adds `-V LIT`, then `V -LIT` |
| `ID LITS 0 HINTS 0` | as above |
| `i K IDS` | once: for each clause of F, in order, a clause that has no other literals. 0: the clause of F is a tautology |
| `q`, `f`, `e` | any number of times: changes of the projection of G |

- IDs grow by one, also over the clauses of `n` and `d`.
- With a circuit of Ganak (`certify CNF CIRCUIT PROOF PROOF.arjun`) there can only be one change of the projection, a larger one
  at the end, and none of its new variables may be defined.
- Checked by `certify --arjun` in `../ganak/lean`, which is proved correct. It says on which line and in which part a proof is wrong.
- `scripts/certify_to_veripb.py` converts it for VeriPB 3, without the changes of the projection.
- `--unicert` writes the same steps for a generic checker instead, see `src/certify_format.cpp`.
- An input without a model has the empty clause as G.
- Autarky needs no rule: the clauses it satisfies are left out of G, its variables are `d` lines with a constant.
- Not covered: weights. With a circuit of Ganak they are, see `Weighted.lean` there.

## Changes of the projection

Minimization and extension of the independent support. X above is the projection after the changes of F. With P and O the
projections of the input and at the end, and k the number of free variables: count of F on P = 2^k * count of G on O.

Each change is about the current clauses 1..m, F's or G's, and their variables. Its IDs start again at m+1 (2m+1 for `q`),
and nothing of it is kept but the new projection.

| Lines | Meaning |
|---|---|
| `q K VARS`, LRAT steps, `e IDS` | VARS is the new projection, a subset or a superset of the current one |
| `f X VARS 0`, more of them, LRAT steps, `e IDS` | X is free, it leaves the projection |

`e K IDS` is like `i`: for each clause that is to be shown, in order, one that has no other literals.

`q`: let S be the smaller of the two projections. The clauses are there twice, m+1..2m are the copy, in which each variable V
that is not in S is N+1+V (N: variables of the CNF). To show, for each V in the larger one but not in S, ascending:
`-V N+1+V`, then `V -(N+1+V)`. So S determines V (Padoa). All are shown from S alone: x because of y and y because of x is
not possible.

`f`: X and VARS, which are equivalent to it, can be flipped together in each model. Of all of them only X is in the
projection. To show, for each clause and each `f` line with a variable in it: the clause with the literals of that line
negated. If a clause has several lines, the one that is last to appear in it is first.
