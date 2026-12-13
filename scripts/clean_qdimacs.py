#!/usr/bin/env python3
# Normalize QDIMACS files into cleaned/ for duplicate detection: usage: clean_qdimacs.py [--sort-clauses] FILE...
import argparse
import os
import sys
from multiprocessing import Pool

sort_clauses = False


def clean(path):
    head, prefix, body = [], [], []
    with open(path) as f:
        for line in f:
            tok = line.split()
            if not tok or tok[0] == "c":
                continue
            if tok[0] == "p":
                head.append(" ".join(tok))
            elif tok[0] in ("a", "e"):
                assert tok[-1] == "0", (path, line)
                lits = sorted(int(t) for t in tok[1:-1])
                prefix.append(" ".join([tok[0]] + [str(v) for v in lits] + ["0"]))
            else:
                assert tok[-1] == "0", (path, line)
                lits = sorted(int(t) for t in tok[:-1])
                body.append(" ".join([str(v) for v in lits] + ["0"]))
    if sort_clauses:
        body.sort()
    out = os.path.join("cleaned", os.path.basename(path))
    with open(out, "w") as f:
        f.write("\n".join(head + prefix + body) + "\n")


def main():
    global sort_clauses
    ap = argparse.ArgumentParser()
    ap.add_argument("--sort-clauses", action="store_true")
    ap.add_argument("files", nargs="+")
    args = ap.parse_args()
    sort_clauses = args.sort_clauses
    os.makedirs("cleaned", exist_ok=True)
    with Pool(os.cpu_count()) as p:
        p.map(clean, args.files, chunksize=1)


if __name__ == "__main__":
    sys.exit(main())
