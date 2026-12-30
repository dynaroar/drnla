# DrNLA: Extending Verification to Non-linear Programs through Dual Re-writing

DrNLA is a hybrid analysis tool that synthesizes linear conditions for nonlinear
branching programs. This repository holds the tool source and benchmarks.

> **Reproduction artifact (TACAS 2027).** A self-contained Docker package that rebuilds the
> paper's result tables with a single command is archived on Zenodo:
> <https://doi.org/10.5281/zenodo.23650588> (concept DOI; always resolves to the latest
> version). Use that for one-command reproduction; use this repository to build and run the
> tool from source.

## Dependencies
- `dyn_instr`: C transformation (our OCaml command-line application; included as a submodule,
  or use the prebuilt binary from the [releases](https://github.com/dynaroar/drnla/releases)).
- `dig`: dynamic invariant engine DIG — source [here](https://github.com/dynaroars/dig).
- `Ultimate Automizer`: static analysis framework — source [here](https://github.com/ultimate-pa/ultimate).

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
- `ctl-pldi13-nla`: various CTL properties, NLA version (C, T2, and FuncTion versions).
- `ctl-pldi13-nlas`: various NLA types (C, T2, and FuncTion versions).
- `ctl-multi`: handcrafted NLA benchmarks (C, T2, and FuncTion versions).

### Building DrNLA

`DrNLA` is built on top of an open-source dynamic analysis engine and a static analysis
framework. Follow the instructions below to set up the running environment. Install the
general dependencies:

```
pip3 install lark z3
sudo cpan -i Time::Out
sudo cpan -i YAML::Tiny
```

#### Build the C instrumentation
`dyn_instr` is our OCaml application for program transformation; it is required for both
dynamic and static analysis (alternatively, use the prebuilt binary from the
[releases](https://github.com/dynaroar/drnla/releases)).
```
git clone git@github.com:dynaroar/drnla.git
git submodule update --init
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
Otherwise, install them to the default directories:
- Install Ultimate to `deps/UAutomizer-linux` — refer to the [usage wiki](https://github.com/ultimate-pa/ultimate/wiki/Usage) (for convenience we provide the compiled version used in our experiments).
- Install DIG to `deps/dig` — refer to the [Dockerfile](https://github.com/dynaroars/dig/blob/master/Dockerfile).

### Build and set up verifiers
We provide a command-line script for testing and CTL verification experiments with different
CTL verifiers (checkout the [releases](https://github.com/dynaroar/drnla/releases) for their
binaries in case you have trouble building them from source):

- Install [T2](https://github.com/mmjb/T2#readme) to `deps/`, built with gcc-5/g++-5.
- Install [FuncTion](https://github.com/caterinaurban/function) to `deps/`; see the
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
$ cd src/
$ ./drnla.py --inp <filename> --refine [k] --prop []
# e.g.
./drnla.py --inp ../test-tmp/ex3/ex3.c --init --refine 4 --prop 'reach'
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
./run nla-term run ddr
# results are saved in <tmpfolder>
```
2. Collect the results:
```
./harvest nocsvs nla-term <tmpfolder>
```
3. All the results are written into LaTeX tables, recording time, synthesis results, and
verification results. For each run, the intermediate results of DrNLA are also saved into
your home temporary directory, `Path().home()/tmp` (create one if it doesn't exist).

Finally, feel free to open an [issue](https://github.com/dynaroar/drnla/issues) if you have
any questions.
