# DrNLA: Context-dependent linearization for CTL verification of non-linear arithmetic programs

DrNLA is a hybrid analysis tool that rewrites nonlinear conditions in C programs into linear
ones, so that verifiers for linear arithmetic can handle them. This repository holds the tool
source, the benchmarks, and the scripts to run them.

- [Quick start with Docker](#quick-start-with-docker)
- [Setup without Docker](#setup-without-docker)
- [Running DrNLA](#running-drnla)
- [Running the benchmarks](#running-the-benchmarks)
- [Reproducing the TACAS 2027 results](#reproducing-the-tacas-2027-results)
- [Development](#development)

## Quick start with Docker

This is the easiest way to run DrNLA. The image contains all dependencies.

1. Clone the repository:
   ```
   git clone https://github.com/dynaroar/drnla.git
   cd drnla
   ```
2. Get the image, in one of two ways:
   ```
   # download the prebuilt image (725 MB)
   wget https://github.com/dynaroar/drnla/releases/download/tacas2027/drnla-repro-image.tar.gz
   make load

   # or build it (15 to 40 minutes, needs network access)
   make image
   ```
   `make image` runs `docker build -t drnla-repro .`. The build downloads `instr.exe`, T2, FuncTion, and the
   Apron libraries as
   [`reproduction-deps-linux-x86_64.zip`](https://github.com/dynaroar/drnla/releases/download/tacas2027/reproduction-deps-linux-x86_64.zip)
   from the [`tacas2027` release](https://github.com/dynaroar/drnla/releases/tag/tacas2027) and checks its sha256.
3. Run DrNLA on one program (about 1 minute):
   ```
   docker run --rm -w /opt/drnla/src --entrypoint /opt/drnla/.venv-dig/bin/python \
       -e CONDA_HOME=/opt/drnla/.venv-dig/bin/python \
       -e ULTIMATE_HOME=/opt/drnla/deps/UAutomizer-linux-0.2.2 \
       drnla-repro drnla.py --inp ../benchmarks/ctl-multi/if-nla-valid.c --refine 16 --prop termination
   ```
   See [Reading the output](#reading-the-output) for the expected result.
4. Check the whole setup, including the verifiers (a few minutes):
   ```
   make smoke
   ```

## Setup without Docker

These steps are for Linux x86-64 and use the prebuilt release assets.

1. Install `gcc`, OpenJDK 11, Python 3.12 (with `venv`), `wget`, and `unzip`. T2 also needs mono 6.8.
2. Clone the repository and create the Python environment:
   ```
   git clone https://github.com/dynaroar/drnla.git
   cd drnla
   python3.12 -m venv .venv-dig
   .venv-dig/bin/pip install -r requirements.txt
   ```
3. Download the prebuilt tools and unpack them into `deps/`:
   ```
   # instr.exe, T2, FuncTion, and the Apron libraries
   wget https://github.com/dynaroar/drnla/releases/download/tacas2027/reproduction-deps-linux-x86_64.zip
   unzip -q reproduction-deps-linux-x86_64.zip

   # DIG and Ultimate
   wget https://github.com/dynaroar/drnla/releases/download/v1.0.0/dig-ultimate-binaries.zip
   unzip -q dig-ultimate-binaries.zip -d deps
   ln -s UAutomizer-linux deps/UAutomizer-linux-0.2.2
   ```
4. Set the environment, from the repository root. Change the Java path if yours is different:
   ```
   export CONDA_HOME="$PWD/.venv-dig/bin/python"
   export ULTIMATE_HOME="$PWD/deps/UAutomizer-linux-0.2.2"
   export APRON_LIB="$PWD/deps/function/aprondeps"
   export PATH="$ULTIMATE_HOME:/usr/lib/jvm/java-11-openjdk-amd64/bin:$PATH"
   mkdir -p ~/tmp
   ```
   Ultimate calls its solvers (`z3`, `cvc4`) by name, so its directory must be on `PATH`.
5. Run DrNLA on one program (about 1 minute):
   ```
   cd src
   ../.venv-dig/bin/python drnla.py --inp ../benchmarks/ctl-multi/if-nla-valid.c --refine 16 --prop termination
   ```

The Ultimate build in `dig-ultimate-binaries.zip` differs slightly from the one in the Docker image,
so results can differ. For other install locations, see the path overrides in [`MANIFEST.md`](MANIFEST.md).

## Running DrNLA

```
drnla.py --inp <file.c> --refine <k> --prop <reach|termination|ltl|ctl>
```
DrNLA does not need T2 or FuncTion. Intermediate files are written to `~/tmp`.

### Reading the output
A successful run on `if-nla-valid.c` ends like this (shortened):
```
----DrNLA Analysis Result:----
 FINAL-OU:MAP:7;exact;(36 == (x * x));<linear condition>;<linear condition for the negation>
 PROPERTY:termination
 RESULT:valid
```
- `FINAL-OU` gives the source line, the nonlinear condition, and the linear conditions that replace it.
- `exact` means that Ultimate validated the rewrite.

The linear conditions, times, and number of iterations differ between runs, because DIG seeds its
dynamic inference from the clock.

### Options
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

## Running the benchmarks

The benchmark suites are in `benchmarks/`; see [`benchmarks/README.md`](benchmarks/README.md) for details:
- `ctl-svcomp`: branching-time properties with nonlinear behaviors (C source, T2, and FuncTion versions).
- `ctl-pldi13small-{nla,nla-rest,nlas}`: CTL benchmarks extended with NLA (C, T2, and FuncTion versions).
- `ctl-multi`: handcrafted NLA benchmarks (C, T2, and FuncTion versions).
- `real-world`: domain kernels; `scripts/run_benchmark_suites.py` runs 10 of them.
- `ctl-diverse`: 320 instances (16 NLA programs x 10 CTL properties, valid and invalid).

`scripts/run_benchmark_suites.py` runs DrNLA on a suite, then T2 and FuncTion on the original and
linearized programs. After the setup without Docker, run it from the repository root:
```
# one program, as a quick check
.venv-dig/bin/python scripts/run_benchmark_suites.py --suites ctl-pldi13small-nlas --limit 1

# one suite
.venv-dig/bin/python scripts/run_benchmark_suites.py --suites ctl-multi

# compare with the expected results; writes results/regression-report.md
.venv-dig/bin/python scripts/regression_diff.py
```
Results are written to `results/benchmark-results.csv`. The script skips programs that are already in
this file; delete it to start again. The other scripts, including those for `ctl-diverse`, are described
in [`scripts/README.md`](scripts/README.md).

With Docker, select the suite with `MASTER_ARGS`:
```
mkdir -p results
docker run --rm -e HOST_UID=$(id -u) -e HOST_GID=$(id -g) -e DO_CLEAN=0 \
    -e MASTER_ARGS="--suites ctl-multi" -v "$(pwd)/results:/work/out" drnla-repro rewrite
```

The older Perl scripts `benchmarks/run` and `benchmarks/harvest` are still included. They need the Perl
modules `Time::Out`, `YAML::Tiny`, and `Statistics::Basic`.

## Reproducing the TACAS 2027 results

With the Docker image from the quick start:
```
make smoke       # quick check over all tables (a few minutes)
make             # all tables (about 11 to 13 hours)
```
To run one table, use `make rewrite` (Table 3), `make verifiers` (Table 4), `make diverse`
(Table 5), or `make context` (Table 6). Results are written to `./results/`. Runs are limited to
6.4 CPUs and 18 GB of memory by default; change this with, for example, `make CPUS=16 MEM=48g`.

The complete artifact is archived on Zenodo: <https://doi.org/10.5281/zenodo.23650588>.

### How to check the smoke test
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


## Development

### Source code
- `src/drnla.py`: DrNLA driver.
- `src/analysis.py`: dual refinement algorithm.
- `src/dynamic.py`: dynamic learning.
- `src/static.py`: static validation.
- `src/solver.py`: SMT solving and constraint handling.
- `src/transform.py`: setup for the C transformation.
- `src/utils/*`: environment setup and other utilities.

### Dependencies
[`MANIFEST.md`](MANIFEST.md) lists all versions tested with DrNLA. The main ones are:

| Tool | Version | Use |
|---|---|---|
| [`dyn_instr`](https://github.com/dynaroar/dyn_instr) | `6e3fe9a` | C instrumentation |
| [DIG](https://github.com/dynaroars/dig) | `a6a4d04` | dynamic invariant inference |
| [Ultimate Automizer](https://github.com/ultimate-pa/ultimate) | 0.2.2, Java 11 | static validation |
| [T2](https://github.com/mmjb/T2) | `10f1373`, mono 6.8 | CTL verifier, benchmarks only |
| [FuncTion](https://github.com/caterinaurban/function) | `bdeeae1`, Apron 4.07.0 | CTL verifier, benchmarks only |

We recommend the prebuilt release assets over building these tools yourself. To work on their source,
use the submodules `deps/dyn_instr`, `deps/dig`, and `deps/ultimate`, which are pinned to these versions:
```
git submodule update --init deps/dyn_instr deps/dig
git submodule update --init --checkout deps/ultimate   # about 1.2 GB, not downloaded by default
```
Do this in a separate clone, not in one where you unpacked the release assets. To build DIG and Ultimate,
follow the instructions in their repositories. To build `dyn_instr`, use OCaml 4.05.0:
```
opam init
opam switch create 4.05.0
opam install dune cil num csv ocamlbuild ocamlfind menhir
cd deps/dyn_instr
dune build src/instr.exe
```

## License

DrNLA is released under the MIT License (see [`LICENSE`](LICENSE)). Third-party licenses are listed in
[`NOTICES.md`](NOTICES.md). If you have any questions, please open an
[issue](https://github.com/dynaroar/drnla/issues).
