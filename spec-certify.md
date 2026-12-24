# Proof format of `--certify`

A proof that Arjun's output G and its definitions have the projected models of the input F(X,Y), X the variables of `c p show`:

- F ⇒ G. So each model of F gives one of G, with the same X.
- G and the definitions ⇒ F. So each model of G gives one of F, with the same X.

G is over the variables of F. A defined variable is not in X and not in G.

Text: `arjun 1`, then one line each, in this order. Variables 1..n and the clauses 1..m are those of the CNF, in the order of the file.

| Line | Meaning |
|---|---|
| `ID LITS 0 HINTS 0` | LRAT step: LITS, by unit propagation over the clauses in HINTS, in that order |
| `o K IDS` | once, K IDs: G is the clauses with these IDs. The clauses before are gone, G's are now 1, 2, .. |
| `n LITS 0` | new variable N, one more than the largest so far: the AND of LITS (true if there are none). Adds the clauses `-N LIT` for each of them, then `N` or not all of them |
| `d V LIT 0` | V := LIT. V is a variable of F that is not in X, not in G, and was not used in an `n` or `d` before. Adds `-V LIT`, then `V -LIT` |
| `ID LITS 0 HINTS 0` | as above |
| `i K IDS` | once, at the end: for each clause of F, in order, a clause that has no other literals. 0: the clause of F is a tautology |

- IDs grow by one, also over the clauses of `n` and `d`.
- Checked by `certify --arjun` in `../ganak/lean`, which is proved correct. It says on which line and in which part a proof is wrong.
- An input without a model has the empty clause as G.
- Autarky needs no rule: the clauses it satisfies are left out of G, its variables are `d` lines with a constant.
- Not covered: extension of the independent set, weights.
