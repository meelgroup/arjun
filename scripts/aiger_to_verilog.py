#!/usr/bin/env python3
# AIGER certificate (e.g. CADET's -f) -> Verilog that test-synth reads. Usage: aiger_to_verilog.py in.aig out.v [in.qdimacs]
# With the QDIMACS, vars in no clause and no port get 1'b0: test-synth wants every var accounted for.
# Inputs and outputs must be named in the symbol table by their QDIMACS var number.
import gzip
import sys


def read_aiger(fn):
    with open(fn, "rb") as f:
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
        s = data[pos:end].decode()
        pos = end + 1
        return s

    inputs = []
    if fmt == "aag":
        inputs = [int(line().split()[0]) for _ in range(I)]
    else:
        inputs = [2 * (i + 1) for i in range(I)]
    outputs = [int(line().split()[0]) for _ in range(O)]
    ands = []
    if fmt == "aag":
        for _ in range(A):
            l, a, b = (int(x) for x in line().split())
            ands.append((l, a, b))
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
            ands.append((l, a, b))
    isym, osym = {}, {}
    for s in data[pos:].decode(errors="replace").splitlines():
        if not s or s[0] == "c":
            break
        k, name = s.split(" ", 1)
        (isym if k[0] == "i" else osym)[int(k[1:])] = name.strip()
    return inputs, outputs, ands, isym, osym


def main():
    inputs, outputs, ands, isym, osym = read_aiger(sys.argv[1])
    name = {}
    for i, lit in enumerate(inputs):
        name[lit >> 1] = "x" + isym[i]
    for l, _, _ in ands:
        name[l >> 1] = "_n%d" % (l >> 1)

    def expr(lit):
        if lit < 2:
            return "1'b%d" % lit
        return ("~" if lit & 1 else "") + name[lit >> 1]

    # CADET adds an output named "result"; only the numbered ones are functions
    outs = [("x" + osym[i], lit) for i, lit in enumerate(outputs) if osym[i].isdigit()]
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
        outs += [("x%d" % v, 0) for v in range(1, nvars + 1) if v not in used and str(v) not in ports]
    with open(sys.argv[2], "w") as f:
        f.write("module cert(%s);\n" % ", ".join(["x" + isym[i] for i in range(len(inputs))] + [o for o, _ in outs]))
        for i in range(len(inputs)):
            f.write("    input x%s;\n" % isym[i])
        for o, _ in outs:
            f.write("    output %s;\n" % o)
        for l, a, b in ands:
            f.write("    wire _n%d;\n    assign _n%d = %s & %s;\n" % (l >> 1, l >> 1, expr(a), expr(b)))
        for o, lit in outs:
            f.write("    assign %s = %s;\n" % (o, expr(lit)))
        f.write("endmodule\n")
    print("c aiger M %d I %d O %d A %d" % (max([l >> 1 for l, _, _ in ands] + [len(inputs)]), len(inputs), len(outputs), len(ands)))


main()
