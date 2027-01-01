[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)
![build](https://github.com/meelgroup/arjun/workflows/build/badge.svg)

# Arjun
A minimal independent set calculator and CNF minimizer that uses a combination
of steps to simplify a CNF such that its count stays the same. Name is taken
from the Hindu myth where [Arjun](https://en.wikipedia.org/wiki/Arjuna) is
known for being the "one who concentrates the most". This system is also used
as a preprocessor for our tool
[ApproxMC](https://github.com/meelgroup/ApproxMC) and should be used in front
of [GANAK](https://github.com/meelgroup/ganak). For the paper, see
[here](http://www.msoos.org/wordpress/wp-content/uploads/2022/08/arjun.pdf).

Note that the simplification part of Arjun contains code from SharpSAT-TD by
Tuukka Korhonen and Matti Jarvisalo, see [this
PDF](https://raw.githubusercontent.com/Laakeri/sharpsat-td/main/description.pdf)
and [this code](https://github.com/Laakeri/sharpsat-td) for details. Note that
treewidth-decomposition is _not_ part of Arjun, instead it is
[here](https://github.com/meelgroup/treedecomp/).

## How to Build
You can try out Arjun [from your browser](https://meelgroup.github.io/arjun/).

It is strongly recommended to not build, but to use the precompiled
binaries as in our [release](https://github.com/meelgroup/arjun/releases).
The second best thing to use is Nix. Simply [install
nix](https://nixos.org/download/) and then:
```shell
nix shell github:meelgroup/arjun
```

Then you will have `arjun` binary available and ready to use.

### Building from source

**Quickest build (auto-fetch the FetchContent-capable deps):

```shell
mkdir build && cd build
cmake ..
make -j8
```

### Building statically

To build a static binary, you first need to build GMP with static library support:

```shell
wget https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz
tar xf gmp-6.3.0.tar.xz
cd gmp-6.3.0
./configure --enable-static --enable-cxx --enable-shared --with-pic
make -j8
sudo make install
cd ..
```

Then point CMake to the installed GMP static libraries (note: use `/usr/local/lib/`,
not a custom build directory, as those may be compiled for the wrong architecture):

```shell
mkdir build && cd build
cmake -DBUILD_SHARED_LIBS=OFF \
    -DGMPXX_LIBRARY=/usr/local/lib/libgmpxx.a \
    -DGMP_INCLUDE_DIR=/usr/local/include \
    ..
make -j8
```

## How to Use to Preprocess
Run it on your instance and it will write a simplified CNF with a reduced
independent set:

```plain
$ ./arjun input.cnf output.cnf
c o [arjun] Input file: input.cnf
c o [arjun] Output file: output.cnf
[...]
c o [arjun] dumped simplified problem to 'output.cnf'
c o [arjun] All done. T: 1.04
```

All of Arjun's own log lines start with `c o ` (comment + `o` for "output").
The simplified CNF written to `output.cnf` will contain (among other things) a
line such as:

```plain
c p show 1 4 5 20 31 0
c p optshow 1 4 5 20 31 7 0
c MUST MULTIPLY BY 1024 0
```

`c p show` is the reduced independent / projection set (see the *Headers*
section below). The `c MUST MULTIPLY BY 1024 0` line says the count of the
simplified CNF must be multiplied by 1024 in order to get the correct count of
the original formula. **If you forget to multiply, the count will be wrong.**

## Only extracting the independent set
In case you are only interested in a reduced independent set (no simplified CNF
output), omit the output file:

```plain
$ ./arjun input.cnf
[...]
c o [arjun] final set size:       5 percent of original:  1.000 %
c p show 1 4 5 20 31 0
c p optshow 1 4 5 20 31 7 0
c MUST MULTIPLY BY 1
c o [arjun] All done. T: 1.04
```

Arjun does not write an output file in this mode; the reduced projection set
is printed to stdout as `c p show ... 0`.

## Certified preprocessing: `--certify`
Arjun can write a proof that its preprocessing for model counting is correct. A
checker written and proved correct in [Lean 4](https://lean-lang.org) verifies
it, so you don't have to trust Arjun. The checker is part of
[GANAK](https://github.com/meelgroup/ganak):

```shell
(cd ganak/lean && lake build)     # once: builds the checker
./arjun --certify out.proof input.cnf
ganak/lean/.lake/build/bin/certify --arjun input.cnf out.proof
```

The checker prints `s CERTIFIED PREPROCESSING`, and how the counts relate:

```plain
c o [certify] count of the input = 2^1 * count of the output on 2 variables
s CERTIFIED PREPROCESSING
```

The proof covers the simplification and the changes of the projection set. It
contains the simplified CNF, no separate output file is written. Weights and
`c p no-touch` are not supported here. The format is described in
[spec-certify.md](spec-certify.md); `scripts/certify_to_veripb.py` converts
proofs for [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) 3, without
the changes of the projection set.

To certify the count itself, preprocessing included and also for weighted
counting, use `ganak --certify`, see
[GANAK's README](https://github.com/meelgroup/ganak#certified-counts-certify).

## Headers / DIMACS extensions
Beyond the standard `p cnf` header and clauses, Arjun's DIMACS parser
understands the following comment-style extensions:

| Header                       | Meaning                                                                                                  |
| ---------------------------- | -------------------------------------------------------------------------------------------------------- |
| `c p show v1 v2 ... 0`       | Projection / independent set (modern, preferred).                                                        |
| `c p optshow v1 v2 ... 0`    | Optional / extended sampling set (a superset of `c p show` that the solver may use as a hint).           |
| `c p weight LIT VALUE`       | Weight of a literal (for weighted counting). Requires `--mode 1`.                                        |
| `c t mc \| pmc \| wmc \| pwmc` | Counting task type: `mc` = model counting, `pmc` = projected MC, `wmc` = weighted MC, `pwmc` = projected weighted MC. |
| `c MUST MULTIPLY BY N`       | Existing count multiplier carried into Arjun (Arjun will combine it with the multiplier it produces).    |
| `c p no-touch v1 v2 ... 0`   | Variables Arjun must keep in simplified CNF. Must be in `c p show` |
| `c ind v1 v2 ... 0`          | Legacy independent-set syntax. Still accepted, but prefer `c p show`. |


### Modes
Arjun supports several top-level modes, selected via command-line flags:

- **Minimize the independent set** when you pass a CNF with no further
  arguments.
- **Weighted counting preprocess** — pass a CNF as an input, and a new file
  like `output.cnf` as an output, and Arjun will produce a simplified CNF
- **Simplify for sampling (`--defs`)** — also write how to turn a solution of
  the simplified CNF into a solution of the input, see
  [Extending solutions](#extending-solutions---defs)
- **Synthesis (`--synth`)** — compute a skolem function for each
  non-input variable in terms of the projection-set variables via CEGR-style
counterexample-guided repair. The output file is required: the skolem
functions, as Verilog (`.v`) or as an AIG (`.aig`):

  ```shell
  ./arjun --synth input.cnf output.v
  ```
- **2QBF (`--2qbf`)** — decide a forall-exists quantified Boolean formula.
  The input is QDIMACS with an `a` block followed by an `e` block (or a CNF
  with `c p show` naming the universals). Arjun prints `s cnf 1 ...` and exits
  with 10 if the formula is true, or prints `s cnf 0 ...` and exits with 20 if
  it is false. A false formula comes with `V` lines: an assignment to the
  universals that no assignment to the existentials can extend to a model. A
  true formula can come with its skolem functions, if you give an output file:

  ```shell
  ./arjun --2qbf input.qdimacs
  ./arjun --2qbf input.qdimacs skolem.aig
  ```

  Both `--synth` and `--2qbf` first try to cover all inputs with a few
  models of the CNF, which gives up by itself when it is not converging. Its
  budget is `--cover` (a work measure, not a time limit); `--cover 0` turns it off.

### Extending solutions (`--defs`)

```shell
./arjun --defs input.defs input.cnf output.cnf
```

Sample (or enumerate) the solutions of `output.cnf`, then extend each of them
to the variables of `input.cnf` using `input.defs`. If all variables are in the
sampling set, this maps the solutions of `output.cnf`, together with the values
of the `f` variables, one-to-one to those of `input.cnf`. So uniform samples stay
uniform. Variables of `output.cnf` outside of its `c p show` are determined by
those in it.

The file starts with `p defs INPUT_VARS OUTPUT_VARS`. Go through its lines in
order, each gives the value of `V`. IDs above `INPUT_VARS` are helper gates, and
a negative literal is a negation:

| Line      | Value of `V`                                                                    |
| --------- | ------------------------------------------------------------------------------- |
| `n V L`   | that of literal `L` of `output.cnf`                                             |
| `f V`     | any, pick it at random. It is not in `output.cnf`                               |
| `a V X Y` | `X AND Y`                                                                       |
| `d V X`   | `X`                                                                             |
| `t V`     | true                                                                            |
| `u V`     | not determined by the sampling set, use a SAT solver                            |

An unsatisfiable input gives `s UNSATISFIABLE`, exit code 20, and no files.
Weights and `c p no-touch` are not supported here.

## Tools

Besides `arjun`, this repository provides:

- `test-synth` (built with `-DENABLE_TESTING=ON`): checks Skolem functions
  against the CNF or QDIMACS file they are for. `test-synth -u in.qdimacs
  funs.aig` checks that every function is there and that F(X, f(X)) holds for
  every X that has a Y; add `-q` for a true 2QBF, where every X must have one.
  It reads `.aig` (Arjun's) and `.v` (Verilog, port `xN` is var N).
- `scripts/aiger_to_verilog.py in.aig out.v [in.qdimacs]`: turns an AIGER
  certificate, e.g. CADET's `-f`, whose inputs and outputs are named by their
  QDIMACS var numbers, into Verilog for `test-synth`. With the QDIMACS file,
  vars in no clause get a constant. Streams the AND gates, so certificates of
  tens of millions of gates fit in memory.
- `scripts/cnf_delta.py`: clause-level delta debugger for DIMACS CNFs.
- `scripts/fuzz_synth_2qbf.py`: fuzzer of `--synth` and `--2qbf`, every
  output checked with `test-synth`.
- `scripts/bench_2qbf.py`: runs `arjun --2qbf` and CADET on QDIMACS files and
  compares the verdicts.
- `scripts/clean_qdimacs.py`: normalizes QDIMACS files (no comments, sorted
  literals), to find duplicate benchmarks.
