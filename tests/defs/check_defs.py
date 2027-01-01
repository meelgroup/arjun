#!/usr/bin/env python3
"""Checks by brute force that --defs maps the solutions one-to-one. Usage: check_defs.py in.cnf out.cnf out.defs"""
import itertools
import sys


def read_cnf(fname):
    with open(fname) as f:
        lines = [line.split() for line in f if line.strip()]
    nvars = next(int(x[2]) for x in lines if x[0] == "p")
    show = [int(v) for x in lines if x[:3] == ["c", "p", "show"] for v in x[3:-1]]
    return nvars, [[int(x) for x in cl[:-1]] for cl in lines if cl[0] not in "cp"], show


def solutions(nvars, clauses):
    for bits in itertools.product([False, True], repeat=nvars):
        vals = dict(enumerate(bits, 1))
        if all(any(vals[abs(x)] == (x > 0) for x in cl) for cl in clauses):
            yield vals


nvars, clauses, show = read_cnf(sys.argv[1])
new_nvars, new_clauses, _ = read_cnf(sys.argv[2])
with open(sys.argv[3]) as f:
    header, *defs = [line.split() for line in f]
assert header == ["p", "defs", str(nvars), str(new_nvars)]
defs = [(d[0], *map(int, d[1:])) for d in defs]
free = [d[1] for d in defs if d[0] == "f"]

extended = []
for new_vals in solutions(new_nvars, new_clauses):
    for bits in itertools.product([False, True], repeat=len(free)):
        vals = dict(zip(free, bits))
        for kind, v, *lits in defs:
            if kind == "f":
                continue
            assert v not in vals and kind in "nadt", (kind, v)
            src = new_vals if kind == "n" else vals
            vals[v] = all(src[abs(x)] == (x > 0) for x in lits)
        extended.append(tuple(vals[v] for v in range(1, nvars + 1)))

expected = {tuple(s.values()) for s in solutions(nvars, clauses)}
assert set(extended) <= expected, "not a solution of the input"
if show:
    extended = [tuple(s[v - 1] for v in show) for s in extended]
    expected = {tuple(s[v - 1] for v in show) for s in expected}
assert len(extended) == len(set(extended)), "a solution came up twice"
assert set(extended) == expected, "a solution is missing"
