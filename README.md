# DrNLA: Context-dependent linearization for CTL verification of non-linear arithmetic programs

DrNLA is a hybrid analysis tool that synthesizes linear conditions for nonlinear
branching programs. This repository holds the tool source and benchmarks.

> **Reproduction artifact (TACAS 2027).** A self-contained Docker package that rebuilds the
> paper's result tables with a single command is archived on Zenodo:
> <https://doi.org/10.5281/zenodo.23650588> (concept DOI; always resolves to the latest
> version). You can also build the same setup from this repository; see
> [Reproducing the paper with Docker](#reproducing-the-paper-with-docker).

## Dependencies

The exact pinned toolchain used for the paper is documented in
[`MANIFEST.md`](MANIFEST.md); the key versions are:

- `dyn_instr`: our OCaml C-transformation tool (submodule, commit **`6e3fe9a`**), built under
  **OCaml 4.05.0**; or use the prebuilt `instr.exe` from the
  [releases](https://github.com/dynaroar/drnla/releases).
- `DIG`: dynamic invariant engine (submodule), commit **`a6a4d04`** (2022-05-21):
  <https://github.com/dynaroars/dig>
- `Ultimate Automizer`: static analysis framework, **0.2.2** (launcher `1.5.800`), run under
  **OpenJDK 11**: <https://github.com/ultimate-pa/ultimate>
- `T2`: CTL verifier, commit **`10f1373`** (2018-02-12), run under **mono 6.8.0.105**:
  <https://github.com/mmjb/T2>
- `FuncTion`: CTL verifier (binary 2023-03-09) with **Apron 4.07.0**:
  <https://github.com/caterinaurban/function>
- `Python` **3.12** for the DIG venv (numpy 1.26.4, sympy 1.13.1, z3-solver 4.13.0.0, lark 1.3.1).

## Source code (main algorithm)
- `src/drnla.py`: DrNLA driver.
- `src/analysis.py`: dual refinement algorithm.
- `src/dynamic.py`: dynamic learning.
- `src/static.py`: static validation.
- `src/solver.py`: SMT solving and constraint handling.
- `src/transform.py`: setup for the C transformation.
- `src/utils/*`: environment setup and other utilities.

## Benchmarks
- `ctl-svcomp`: branching-time properties with nonlinear behaviors (C source, T2, and FuncTion versions).
- `ctl-pldi13small-{nla,nla-rest,nlas}`: CTL benchmarks extended with NLA (C, T2, and FuncTion versions).
- `ctl-multi`: handcrafted NLA benchmarks (C, T2, and FuncTion versions).
- `real-world`: domain kernels; the paper evaluates 10 of them, listed in `scripts/run_benchmark_suites.py`.
- `ctl-diverse`: 320 instances (16 NLA programs x 10 CTL properties, valid and invalid).

## Reproducing the paper with Docker

Docker and `make` are the only requirements. Building needs network access and takes about 15 to 40 minutes.
```
make image       # build the drnla-repro image
make smoke       # quick check over all tables (a few minutes)
make             # all tables (about 11 to 13 hours)
```
To run one table, use `make rewrite` (Table 3), `make verifiers` (Table 4), `make diverse`
(Table 5), or `make context` (Table 6). Results are written to `./results/`. Runs are limited to
6.4 CPUs and 18 GB of memory by default; change this with, for example, `make CPUS=16 MEM=48g`.

#### How to check the smoke test
`make smoke` runs a few programs through every step to check that the setup works. It does not
reproduce the full tables. A successful run ends with `== done (all)` and gives these results:

| Paper table | File in `results/` | Expected result |
|---|---|---|
| Table 3 | `regression-report.md`, section 1 | 1 match, 0 mismatches |
| Table 4 | `regression-report.md`, section 2 | 4 matches, 0 mismatches |
| Table 5 | `t2_diverse_results.csv`, `function_diverse_results.csv` | 3 rows each; FuncTion reports `UNKNOWN` for all 3 |
| Table 6 | `reach-ctx-reproduced.md` | 2 programs, `correct` with context and `incorrect` without; same as in `reach-ctx-inputs/reach-ctx-results-paper.md` |

The report lists the other 101 programs as missing because the smoke test skips them. Times differ
between machines. T2 sometimes crashes at random under mono; if a T2 result differs, delete
`results/` and run the test again.

#### Using the prebuilt image
To skip the build, get `drnla-repro-image.tar.gz` from the
[`tacas2027` release](https://github.com/dynaroar/drnla/releases/tag/tacas2027), put it in this directory, and run
`make load`.

#### Building with Docker directly
`make image` and `make smoke` run these commands, plus the resource limits:
```
docker build -t drnla-repro .
mkdir -p results
docker run --rm -e HOST_UID=$(id -u) -e HOST_GID=$(id -g) \
    -v "$(pwd)/results:/work/out" drnla-repro smoke
```
Replace `smoke` with `all`, `rewrite`, `verifiers`, `diverse`, or `context` for the other runs.

#### Prebuilt dependencies
The `Dockerfile` downloads
[`reproduction-deps-linux-x86_64.zip`](https://github.com/dynaroar/drnla/releases/download/tacas2027/reproduction-deps-linux-x86_64.zip)
from the [`tacas2027` release](https://github.com/dynaroar/drnla/releases/tag/tacas2027) and checks
its sha256, so you do not need to download it yourself. It contains the Linux x86-64 binaries used for the paper:

| Path in the zip | Contents |
|---|---|
| `deps/dyn_instr/_build/default/src/instr.exe` | C instrumentation tool |
| `deps/T2/` | T2 |
| `deps/function/function` | FuncTion |
| `deps/function/aprondeps/` | Apron libraries for FuncTion |

To use the same binaries without Docker, unpack the zip in the repository root and set the Apron path:
```
wget https://github.com/dynaroar/drnla/releases/download/tacas2027/reproduction-deps-linux-x86_64.zip
unzip reproduction-deps-linux-x86_64.zip
export APRON_LIB="$PWD/deps/function/aprondeps"
```
DIG and Ultimate are not in the zip. The Docker build prepares them from their pinned versions.
Third-party licenses are listed in [`NOTICES.md`](NOTICES.md).

### Building DrNLA

`DrNLA` is built on top of an open-source dynamic analysis engine and a static analysis
framework. Follow the instructions below to set up the running environment. Install the
general dependencies:

```
pip3 install numpy==1.26.4 sympy==1.13.1 z3-solver==4.13.0.0 beartype==0.22.9 lark==1.3.1
sudo cpan -i Time::Out
sudo cpan -i YAML::Tiny
sudo cpan -i Statistics::Basic
```

#### Build the C instrumentation
`dyn_instr` is our OCaml application for program transformation; it is required for both
dynamic and static analysis (alternatively, use the prebuilt binary from the
[releases](https://github.com/dynaroar/drnla/releases)).
```
git clone https://github.com/dynaroar/drnla.git
cd drnla
git submodule update --init deps/dyn_instr
opam init
opam switch create 4.05.0
opam install dune cil num csv ocamlbuild ocamlfind menhir
cd deps/dyn_instr
dune build src/instr.exe
```

#### Install the dynamic and static analysis tools
DrNLA uses two open-source projects, `DIG` and `UAutomizer` (see the Dependencies section).
To point at custom installs, set the environment variables:

```
export CONDA_HOME="/path/to/python3"              # skip if your python3 >= 3.9.5
export DIG_HOME="/path/to/dig/src/dig.py"
export ULTIMATE_HOME="/path/to/UAutomizer-linux"  # default: deps/UAutomizer-linux
```
We recommend the prebuilt release assets instead of building these tools yourself:
- **Docker image** ([`tacas2027` release](https://github.com/dynaroar/drnla/releases/tag/tacas2027)):
  contains DIG and Ultimate in the versions used for the paper. Use this to reproduce the paper's results.
- **`dig-ultimate-binaries.zip`** ([v1.0.0 release](https://github.com/dynaroar/drnla/releases/tag/v1.0.0)):
  DIG and Ultimate for use without Docker; unpack it in `deps/`, without downloading the `deps/dig` submodule. Its Ultimate build and settings differ
  slightly from the paper's, so results can differ.

> **Note.** For development, the sources are submodules pinned to the paper's versions: `deps/dig`
> (commit `a6a4d04`) and `deps/ultimate` (`v0.2.2`). To build them, follow the instructions in the
> [DIG](https://github.com/dynaroars/dig) and [Ultimate](https://github.com/ultimate-pa/ultimate) repositories.
> `deps/ultimate` needs about 1.2 GB and is not downloaded by default. To get it, run
> `git submodule update --init --checkout deps/ultimate`.

Ultimate calls its bundled solvers (`z3`, `cvc4`) by name, so its directory must be on `PATH`.
Without them, exact results degrade to approximate:
```
export PATH="/path/to/UAutomizer-linux:$PATH"
```

The drivers in `scripts/` look for Ultimate in `deps/UAutomizer-linux-0.2.2`.

### Build and set up verifiers
We provide a command-line script for testing and CTL verification experiments with different
CTL verifiers (checkout the [releases](https://github.com/dynaroar/drnla/releases) for their
binaries in case you have trouble building them from source):

- Install [T2](https://github.com/mmjb/T2#readme) (commit **`10f1373`**) to `deps/`, run under mono 6.8.0.105.
- Install [FuncTion](https://github.com/caterinaurban/function) (binary 2023-03-09, Apron 4.07.0) to `deps/`; see the
  [homepage](https://caterinaurban.github.io/project/function/) for details.

```
# Example commands for FuncTion and T2
./function tests/ctl/or_test.c -ctl "AX{x==0}" -precondition "x == 1" -domain polyhedra
mono src/bin/Debug/T2.exe -input_t2 test/ax_test_2.t2 -CTL "[AG](p <= 0 || [AX](p <= 0))"
```

### Running DrNLA

You don't need any CTL verifiers to run DrNLA; the current version supports synthesis and
program rewriting. Example command for a C program:
```
# from the DrNLA root directory
cd src/
./drnla.py --inp <filename> --refine <k> --prop <reach|termination|ltl|ctl>
# e.g.
./drnla.py --inp ../benchmarks/ctl-multi/if-nla-valid.c --refine 16 --prop termination
```
Other options:

 ```
usage: drnla [-h] [--inp INP] [--init-ou] [--bv] [--log {0,1,2,3,4}] [--timeout TIMEOUT] [--refine REFINE] [--snaps SNAPS] [--repeat REPEAT] [--upper UPPER]
             [--lbnd [LBND]] [--prop {reach,termination,ltl,ctl}] [--verdict VERDICT] [--tmpdir TMPDIR]
DrNLA
optional arguments:
  -h, --help            show this help message and exit
  --inp INP, -i INP     input c program
  --init-ou, -init      initial OU mapping for IF ELSE
  --bv, -bv             flag to run initial dynamic analysis on the input directly
  --log {0,1,2,3,4}, -log {0,1,2,3,4}
                        set logger level info
  --timeout TIMEOUT, -timeout TIMEOUT
                        set timeout (s)
  --refine REFINE, -refine REFINE
                        set the number of refinement iterations
  --snaps SNAPS, -snaps SNAPS
                        set the number of snaps/models in cex generalization
  --repeat REPEAT, -repeat REPEAT
                        set the repeat bound for the same variable snap
  --upper UPPER, -upper UPPER
                        set the upper bound for normalized template invariants
  --lbnd [LBND], -lbnd [LBND]
                        set loop bound for non-terminating loop
  --prop {reach,termination,ltl,ctl}, -prop {reach,termination,ltl,ctl}
                        select which property to verify
  --verdict VERDICT, -verdict VERDICT
                        user provided desired IF condition
  --tmpdir TMPDIR, -tmpdir TMPDIR
                        set temporary path for intermediate files
 ```

### Benchmarking and testing with DrNLA

Inside the `benchmarks` directory, we provide a script to run various tools on all the
benchmark sets.
1. Execute the benchmarks:
```
# ./run [benchmarks] run [tool-name: t2 | ddr | function | ultimate]
# N.B. ddr is a shortcut to run DrNLA in the script
./run ctl-multi run ddr
# results are saved in <tmpfolder>
```
2. Collect the results:
```
./harvest nocsvs ctl-multi <tmpfolder>
```
3. All the results are written into LaTeX tables, recording time, synthesis results, and
verification results. For each run, the intermediate results of DrNLA are also saved into
your home temporary directory, `Path().home()/tmp` (create one if it doesn't exist).

DIG seeds its dynamic inference from wall-clock time, so the inferred invariants, and with them
the number of refinement iterations, can differ slightly between runs. This is expected; see
[`MANIFEST.md`](MANIFEST.md).

DrNLA is released under the MIT License (see [`LICENSE`](LICENSE)).

Finally, feel free to open an [issue](https://github.com/dynaroar/drnla/issues) if you have
any questions.
