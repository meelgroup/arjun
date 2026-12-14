#!/usr/bin/env python3
# AIGER certificate (e.g. CADET's -f) -> Verilog that test-synth reads. Usage: aiger_to_verilog.py in.aig out.v [in.qdimacs]
# With the QDIMACS, vars in no clause and no port get 1'b0: test-synth wants every var accounted for.
# Inputs and outputs must be named in the symbol table by their QDIMACS var number.
# The ANDs are streamed to out.v.ands (no per-AND Python objects: CADET writes 40M+ of them), then joined.
import gzip
import os
import shutil
import sys


def main():
    with open(sys.argv[1], "rb") as f:
        data = f.read()
    pos = data.index(b"\n")
    hdr = data[:pos].split()
    pos += 1
    fmt = hdr[0].decode()
    _, I, L, O, A = (int(x) for x in hdr[1:6])
    if L:
        sys.exit("latches not supported")

    def line():
        nonlocal pos
        end = data.index(b"\n", pos)
        s = data[pos:end]
        pos = end + 1
        return s

    in_vars = [int(line().split()[0]) >> 1 for _ in range(I)] if fmt == "aag" else list(range(1, I + 1))
    in_idx = {v: i for i, v in enumerate(in_vars)}
    outputs = [int(line().split()[0]) for _ in range(O)]

    # input names are known only after the ANDs (symbol table): refer to input i as a placeholder, fixed below
    def expr(lit):
        if lit < 2:
            return "1'b%d" % lit
        v = lit >> 1
        i = in_idx.get(v)
        return ("~" if lit & 1 else "") + ("\x00%d\x00" % i if i is not None else "_n%d" % v)

    tmp = sys.argv[2] + ".ands"
    maxvar = I
    with open(tmp, "w") as out:
        if fmt == "aag":
            for _ in range(A):
                l, a, b = (int(x) for x in line().split())
                maxvar = max(maxvar, l >> 1)
                out.write("    wire _n%d;\n    assign _n%d = %s & %s;\n" % (l >> 1, l >> 1, expr(a), expr(b)))
        else:
            def num():
                nonlocal pos
                x, sh = 0, 0
                while True:
                    c = data[pos]
                    pos += 1
                    x |= (c & 0x7F) << sh
                    if not c & 0x80:
                        return x
                    sh += 7
            for i in range(A):
                l = 2 * (I + i + 1)
                a = l - num()
                b = a - num()
                out.write("    wire _n%d;\n    assign _n%d = %s & %s;\n" % (l >> 1, l >> 1, expr(a), expr(b)))
            maxvar = I + A

    isym, osym = {}, {}
    for s in data[pos:].decode(errors="replace").splitlines():
        if not s or s[0] == "c":
            break
        k, name = s.split(" ", 1)
        (isym if k[0] == "i" else osym)[int(k[1:])] = name.strip()
    del data
    inames = ["x" + isym[i] for i in range(I)]

    # CADET adds an output named "result"; only the numbered ones are functions
    outs = [("x" + osym[i], expr(lit)) for i, lit in enumerate(outputs) if osym[i].isdigit()]
    if len(sys.argv) > 3:
        nvars, used = 0, set()
        with (gzip.open if sys.argv[3].endswith(".gz") else open)(sys.argv[3], "rt") as f:
            for l in f:
                if l[:1] in ("c", "a", "e", ""):
                    continue
                if l[0] == "p":
                    nvars = int(l.split()[2])
                    continue
                used.update(abs(int(x)) for x in l.split())
        ports = set(isym.values()) | {o[1:] for o, _ in outs}
        outs += [("x%d" % v, "1'b0") for v in range(1, nvars + 1) if v not in used and str(v) not in ports]

    def fix(s):
        if "\x00" not in s:
            return s
        parts = s.split("\x00")
        return "".join(inames[int(p)] if k % 2 else p for k, p in enumerate(parts))

    with open(sys.argv[2], "w") as f:
        f.write("module cert(%s);\n" % ", ".join(inames + [o for o, _ in outs]))
        for n in inames:
            f.write("    input %s;\n" % n)
        for o, _ in outs:
            f.write("    output %s;\n" % o)
        with open(tmp) as t:
            if I:
                for l in t:
                    f.write(fix(l))
            else:
                shutil.copyfileobj(t, f)
        for o, e in outs:
            f.write("    assign %s = %s;\n" % (o, fix(e)))
        f.write("endmodule\n")
    os.remove(tmp)
    print("c aiger M %d I %d O %d A %d" % (maxvar, I, O, A))


main()
