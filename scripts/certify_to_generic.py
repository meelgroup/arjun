#!/usr/bin/env python3
"""Converts a proof of "arjun --certify" for a generic checker, github.com/chris-ai1/model-counting-proof-language
Usage: certify_to_generic.py INPUT.cnf PROOF OUT, then: check-simplify OUT.cert OUT.input

The checker knows nothing about CNFs or this proof. A certificate calls functions of the library "simplify", which is proven in Lean.
Its answer is the simplified problem and a number k: the count of the input is 2^k times that of the simplified problem."""
import gzip
import json
import sys


def die(m):
    sys.exit("certify_to_generic: " + m)


def sh(x):
    return json.dumps(x, separators=(",", ":"))


def read_cnf(name):
    """The number of variables, the clauses as they are in the file, and the shown variables."""
    n, cs, cur, show = 0, [], [], None
    with (gzip.open if name.endswith('.gz') else open)(name, 'rt') as f:
        text = f.readlines()
    for line in text:
        t = line.split()
        if t[:3] == ["c", "p", "show"]:
            show = (show or []) + [int(x) for x in t[3:] if x != "0"]
        elif t and t[0] == "p":
            n = int(t[2])
        elif t and t[0] != "c":
            for x in map(int, t):
                if x:
                    cur.append(x)
                else:
                    cs.append(cur)
                    cur = []
    return n, cs, sorted(set(show)) if show is not None else list(range(1, n + 1))


class Writer:
    """The lines of a certificate."""

    def __init__(self, f, library):
        self.f, self.at = f, 0
        f.write(f"library {library}\n")

    def put(self, s):
        self.f.write(f"{self.at} := {s}\n")
        self.at += 1
        return self.at - 1

    def delete(self, *xs):
        if xs:
            self.f.write("delete " + " ".join(map(str, xs)) + "\n")

    def learn(self, D, steps, line=1000000):
        """Adds these clauses, [literals, places of the hints], to D, in lists of about this many characters."""
        cur, long = [], 0

        def flush(D):
            x = self.put("literal list(Rup) [" + ",".join(cur) + "]")
            y = self.put(f"learn {D} {x}")
            self.delete(D, x)
            return y
        for s in steps:
            cur.append(sh(s))
            long += len(cur[-1]) + 1
            if long > line:
                D = flush(D)
                cur, long = [], 0
        return flush(D) if cur else D


def lines(name):
    with open(name) as f:
        if f.readline().split() != ["arjun", "1"]:
            die("not a proof of Arjun")
        for line in f:
            t = line.split()
            if t:
                yield [t[0]] + [int(x) for x in t[1:]] if t[0].isalpha() else [int(x) for x in t]


def step(t):
    """An LRAT line without its ID. A clause with ID i is at place i - 1."""
    z = t.index(0)
    return [t[1:z], [h - 1 for h in t[z + 1:-1]]]


class Part:
    """The part of a certificate for one proof."""

    def __init__(self, w, n, cs, show, proof):
        self.w, self.n, self.show, self.ls, self.at = w, n, show, list(lines(proof)), 0
        self.P = w.put("literal Problem " + sh([[n, cs], show]))
        self.r = None

    def next(self, kind):
        self.at += 1
        t = self.ls[self.at - 1] if self.at <= len(self.ls) else ["the end"]
        if t[0] != kind:
            die(f"'{kind}' expected, not '{t[0]}'")
        return t

    def lrat(self):
        res = []
        while self.at < len(self.ls) and isinstance(self.ls[self.at][0], int):
            res.append(step(self.ls[self.at]))
            self.at += 1
        return res

    def ints(self, x):
        return self.w.put("literal list(int) " + sh(x))

    def then(self, r):
        """r comes after all others."""
        if self.r is not None:
            s = self.w.put(f"chain {self.r} {r}")
            self.w.delete(self.r, r)
            r = s
        self.r = r

    def determined(self, P):
        """A 'q' group for the problem at P: the new projection, and the address of a Determined."""
        w, new = self.w, sorted(self.next("q")[2:])
        a, b = set(self.show), set(new)
        if not (a <= b or b <= a):
            die("the new projection is neither smaller nor larger")
        small, big = (sum(1 << v for v in s) for s in (a & b, a | b))
        F, s, o = w.put(f"formula {P}"), w.put(f"literal int {small}"), w.put(f"literal int {big}")
        T = w.put(f"twice {F} {s}")
        D = w.learn(w.put(f"start {T}"), self.lrat())
        x = self.ints([i - 1 for i in self.next("e")[2:]])
        d = w.put(f"determined {D} {F} {s} {o} {x}")
        w.delete(D, F, s, o, x, T)
        return new, d

    def changes(self, P, cs):
        """All changes of the projection that come next, for the problem at P with the clauses cs. The address of the last problem."""
        w = self.w
        while self.at < len(self.ls) and self.ls[self.at][0] in ("q", "f"):
            if self.ls[self.at][0] == "q":
                new, d = self.determined(P)
                x = self.ints(new)
                r = w.put(f"reproject {d} {P} {x}")
                w.delete(d, x)
            else:
                group = [0] * (self.n + 1)
                g = 0
                while self.ls[self.at][0] == "f":
                    g += 1
                    for v in self.next("f")[1:-1]:
                        group[v] = g
                F = w.put(f"formula {P}")
                D = w.learn(w.put(f"start {F}"), self.lrat())
                ids, by = iter(self.next("e")[2:]), []
                for c in cs:
                    here = [group[abs(l)] for l in c if group[abs(l)]]
                    of = {k: next(ids) - 1 for k in reversed(dict.fromkeys(here))}      # Arjun has the last group first
                    by += [of[k] for k in here]
                x, y = self.ints(group), self.ints(by)
                r = w.put(f"flips {D} {P} {x} {y}")
                new = [v for v in self.show if not group[v]]
                w.delete(D, F, x, y)
            self.show = new
            Q = w.put(f"left {r}")
            w.delete(P)
            self.then(r)
            P = Q
        return P

    def output(self, P, cs):
        """From the problem at P to the output: its address and clauses."""
        w, n = self.w, self.n
        F = w.put(f"formula {P}")
        learnt = self.lrat()
        D = w.learn(w.put(f"start {F}"), learnt)
        ids = [i - 1 for i in self.next("o")[2:]]
        out = [cs[i] if i < len(cs) else learnt[i - len(cs)][0] for i in ids]
        x, y = self.ints(ids), self.ints(self.show)
        Q = w.put(f"pick {D} {x} {y}")
        a = w.put(f"follows {P} {D} {Q} {x}")
        w.delete(D, F, x, y)
        defs, last = [], n
        while self.ls[self.at][0] in ("n", "d"):
            t = self.next(self.ls[self.at][0])
            if t[0] == "n":
                last += 1
                defs.append([last, t[1:-1]])
            else:
                defs.append([t[1], [t[2]]])
        x, y = w.put(f"literal int {last}"), w.put("literal list(Def) " + sh(defs))
        b = w.put(f"define {Q} {x} {y}")
        w.delete(x, y)
        R = w.put(f"big {b}")
        F = w.put(f"formula {R}")
        E = w.learn(w.put(f"start {F}"), self.lrat())
        x = self.ints([i - 1 for i in self.next("i")[2:]])
        c = w.put(f"follows {R} {E} {P} {x}")
        r = w.put(f"reduce {a} {b} {c}")
        w.delete(P, a, b, c, x, E, F, R)
        self.then(r)
        return Q, out

    def end(self):
        if self.at < len(self.ls):
            die(f"'{self.ls[self.at][0]}' line at the end is not supported")


def main(cnf, proof, out):
    n, cs, show = read_cnf(cnf)
    with open(out + ".input", "w") as f:
        f.write(sh([[n, cs], show]) + "\n")
    with open(out + ".cert", "w") as f:
        w = Writer(f, "simplify")
        p = Part(w, n, cs, show, proof)
        p.changes(*p.output(p.changes(p.P, cs), cs))
        p.end()
        w.put(f"simplified {p.r}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(*sys.argv[1:])
