#!/usr/bin/env python3
"""Converts a proof of "arjun --certify" for VeriPB 3.
Usage: certify_to_veripb.py INPUT.cnf PROOF OUT, then: veripb -c OUT.opb OUT.pbp OUT-output.opb"""

import gzip
import sys


def var(v):
    return f"x{v}"


def term(l):
    return ("~" if l < 0 else "") + var(abs(l))


def constraint(lits):
    return " ".join(f"1 {term(l)}" for l in lits) + " >= 1"


def read_cnf(fname):
    n, clauses, cl, shown = 0, [], [], None
    with (gzip.open if fname.endswith(".gz") else open)(fname, "rt") as f:
        for line in f:
            w = line.split()
            if w[:3] == ["c", "p", "show"]:
                shown = (shown or []) + [int(x) for x in w[3:] if x != "0"]
            if not w or w[0][0] == "c":
                continue
            if w[0] == "p":
                n = int(w[2])
                continue
            for x in map(int, w):
                if x:
                    cl.append(x)
                else:
                    clauses.append(tuple(dict.fromkeys(cl)))
                    cl = []
    return n, clauses, set(range(1, n + 1) if shown is None else shown)


class Converter:
    def __init__(self, n, clauses, shown, out):
        self.out = out
        self.clauses = clauses
        self.shown = shown
        self.last = len(clauses)  # ID in the VeriPB proof
        self.next_var = n + 1
        self.output = []
        self.kept = set()  # of the clauses before the output, those that are in it
        self.sub = {}  # defined variable -> literal, over variables with no definition
        self.new_vars = []  # their clauses, with the value that satisfies them
        self.skipped = 0
        self.log(f"pseudo-Boolean proof version 3.0\nf {len(clauses)}")

    def log(self, s):
        self.out.write(s + " ;\n")

    def lit(self, l):
        t = self.sub.get(abs(l))
        return l if t is None else t if l > 0 else -t

    def mapped(self, lits):
        """None: always true"""
        c = dict.fromkeys(map(self.lit, lits))
        return None if any(-l in c for l in c) else list(c)

    def add(self, rule):
        self.log(rule)
        self.last += 1
        return self.last

    def red(self, lits, witness):
        return self.add(f"red {constraint(lits)} : {witness}")

    def rup(self, lits, hints):
        return self.add(f"rup {constraint(lits)} : {' '.join(['~', *map(str, hints)])}")

    def delete(self, i, hints):
        """VeriPB checks that the rest implies the clause. Without the hints it searches"""
        self.log(f"del id {i} : : subproof\nrup >= 1 : {' '.join(map(str, [-1, *hints]))} ;\nqed : -1")
        self.last += 2

    def ids(self, rule, ids):
        for i in range(0, len(ids), 1000):
            self.log(f"{rule} {' '.join(map(str, ids[i:i + 1000]))}")

    def projection(self, lines, w):
        """VeriPB needs a formula for a variable that enters or leaves, the proof has none: only the new projection is used"""
        while w[0] != "e":
            if w[0] == "q":
                self.shown = {int(x) for x in w[2:]}
                self.skipped += 1
            elif w[0] == "f":
                self.shown.discard(int(w[1]))
                self.skipped += 1
            w = next(lines).split()

    def step(self, w, ids):
        """ids: from those of our proof to those of VeriPB's, None if the clause is always true"""
        nums = list(map(int, w))
        assert nums[0] == len(ids), f"wrong ID: {' '.join(w)}"
        z = nums.index(0)
        c = self.mapped(nums[1:z])
        hints = [ids[h] for h in nums[z + 1:-1] if ids[h] is not None]
        ids.append(None if c is None else self.rup(c, hints))
        return ids[-1], hints

    def new_var(self, lits, ids):
        x = self.next_var
        self.next_var += 1
        c = list(map(self.lit, lits))
        made = []
        for a in c:
            made.append((self.red([-x, a], f"{var(x)} -> 0"), 0))
            ids.append(made[-1][0])
        if any(-a in c for a in c):
            ids.append(None)
        else:
            made.append((self.red([x, *dict.fromkeys(-a for a in c)], f"{var(x)} -> 1"), 1))
            ids.append(made[-1][0])
        self.new_vars.append((x, made))

    def convert(self, lines):
        ids, derived = list(range(len(self.clauses) + 1)), []
        assert next(lines).split() == ["arjun", "1"], "not a proof of arjun --certify"
        for line in lines:  # F => G
            w = line.split()
            if w[0] == "o":
                break
            if w[0] in ("q", "f"):
                self.projection(lines, w)
            else:
                self.step(w, ids)
                derived.append(tuple(map(int, w[1:w.index("0")])))
        known = [(), *self.clauses, *derived]
        output = list(map(int, w[2:]))
        for i in output:
            self.output.append(self.rup(known[i], [i]) if i in self.kept else i)
            self.kept.add(i)
        m = len(self.clauses)
        self.ids("core id", [i for i in self.output if i > m])
        self.ids("del id", [i for i in range(m + 1, len(known)) if i not in self.kept])
        self.write_output([known[i] for i in output])

        ids, lemmas = [0, *self.output], []  # G and the definitions => F
        for line in lines:
            w = line.split()
            if w[0] == "i":
                break
            if w[0] == "n":
                self.new_var(list(map(int, w[1:-1])), ids)
            elif w[0] == "d":
                self.sub[int(w[1])] = self.lit(int(w[2]))
                ids += [None, None]
            else:
                lemmas.append(self.step(w, ids))
        implied = [ids[int(i)] if i != "0" else None for i in w[2:]]
        lemmas = [x for x in lemmas if x[0] is not None]
        self.skipped += sum(1 for line in lines if line[:1] in ("q", "f"))
        self.remove_input(implied, lemmas)
        self.out.write("output EQUIENUMERABLE FILE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")

    def remove_input(self, implied, lemmas):
        self.ids("core id", [i for _, made in self.new_vars for i, _ in made] + [i for i, _ in lemmas])
        # All variables get their definition in one step: "sel" implies them, then it is set
        equal, of_var = [], {}
        for v, l in self.sub.items():
            for a, b in ((-v, l), (v, -l)):
                self.last += 1
                self.log(f"red 1 ~sel {constraint([a, b])} : sel -> 0")
                equal.append((self.last, v, l))
                of_var.setdefault(v, []).append(self.last)
        if equal:
            sel = self.add("red 1 sel >= 1 : sel -> 1 " + " ".join(f"{var(v)} -> {term(l)}" for v, l in self.sub.items()))
            self.ids("core id", [i for i, _, _ in equal] + [sel])
        for i, (c, by) in enumerate(zip(self.clauses, implied), 1):
            if i in self.kept:
                continue
            if any(-l in c for l in c):
                self.log(f"del id {i}")
                continue
            hints = [e for l in c for e in of_var.get(abs(l), [])]
            self.delete(i, ([sel, *hints] if hints else []) + ([] if by is None else [by]))
        for i, v, l in equal:
            self.log(f"del id {i} : {var(v)} -> {term(l)}")
        if equal:
            self.log(f"del id {sel} : sel -> 1")
        for i, hints in reversed(lemmas):
            self.delete(i, hints)
        for x, made in reversed(self.new_vars):
            for i, value in reversed(made):
                self.log(f"del id {i} : {var(x)} -> {value}")


def write_opb(fname, clauses, shown):
    with open(fname, "w") as f:
        f.write("preserved: " + "".join(var(v) + " " for v in sorted(shown)) + ";\n")
        f.writelines(constraint(c) + " ;\n" for c in clauses)


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    n, clauses, shown = read_cnf(sys.argv[1])
    out = sys.argv[3]
    with open(sys.argv[2]) as proof, open(out + ".pbp", "w") as f:
        conv = Converter(n, clauses, shown, f)
        conv.write_output = lambda cls: write_opb(out + "-output.opb", cls, conv.shown)
        conv.convert(proof)
    write_opb(out + ".opb", clauses, conv.shown)
    if conv.skipped:
        print(f"c NOT converted: {conv.skipped} changes of the projection. VeriPB's proof is about the projection after those of the input")


main()
