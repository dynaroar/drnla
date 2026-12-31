# Reproduction environment manifest

This records the exact pinned toolchain used for the paper's experiments so the
results can be reproduced. Reported **timings** were measured on the reference
machine below and vary by machine.

**Expected variation between runs.** DIG seeds its dynamic inference from wall-clock time, so
each run can infer a different set of invariants. This changes how many refinement iterations
DrNLA needs, so iteration counts and times that differ slightly from the paper are expected.
Occasionally a benchmark's label also changes, for example when a run reaches the timeout
before its rewrite validates.

**Reference machine:** Ubuntu 22.04 LTS (x86-64), Intel Core i7-8550U
(4 cores / 8 threads), 31 GiB RAM.

## Core tool

| Component | Version / commit | Notes |
|---|---|---|
| DrNLA (`src/drnla.py`) | this repository | |
| DIG | **`a6a4d04`** (2022-05-21) | the unique version satisfying all three DrNLA requirements (see rationale below) |
| DIG OCaml instrumenter | `instr.exe` built from `EXTERNAL_FILES/develop.zip` (CIL) | built under **OCaml 4.05.0** |
| dyn_instr | **`6e3fe9a`** (2022-06-30) | prebuilt `instr.exe` |
| Python (DIG venv) | **3.12** | numpy 1.26.4, sympy 1.13.1, z3-solver 4.13.0.0, lark 1.3.1, beartype 0.22.9 |

## OS and build toolchain

| Component | Version | Notes |
|---|---|---|
| OS | Ubuntu 22.04 (x86-64) | |
| gcc | **11.4.0** | compiles DIG's instrumented C for trace generation |
| binutils `as` | **2.38** | |
| OCaml | **4.05.0** | used only to build DIG's CIL `instr.exe` |
| CIL | `develop.zip` (2016 snapshot, in `deps/dig/EXTERNAL_FILES/`) | source for `instr.exe` |
| Java | OpenJDK **11** | runs Ultimate 0.2.2 |
| mono | **6.8.0.105** | runs T2 |
| Apron | **4.07.0** | FuncTion's numerical domains |

### DIG version rationale
`a6a4d04` is the unique version meeting three simultaneous DrNLA requirements:
1. `writeresults` emits `f"{inv} {deg}"`; `dynamic.py:get_invars` keeps only degree-1
   invariants via `if inv[-1]=="1"` (e.g. `4ee9b94` emits plain `inv` → `SyntaxError`).
2. `SymStates.mmaximize` exists (the widen refinement path).
3. OCaml `instr.exe` instrumentation (pre-pycparser, before 2023-02).

**Import-path note:** DrNLA imports `SymStates` from `deps/dig/src`, so `deps/dig`
itself (not just the `DIG_HOME` env var) must point at the `a6a4d04` checkout.

## Downstream verifiers

| Component | Version | Invocation |
|---|---|---|
| Ultimate Automizer | **0.2.2**, launcher `equinox.launcher_1.5.800` | under **Java 11**; used for both static validation and the reachability-with-context experiment |
| T2 | commit **`10f1373`** (2018-02-12), in `deps/T2` | `mono src/bin/Debug/T2.exe -input_t2 <f.t2> -CTL "<prop>"` |
| FuncTion | binary (2023-03-09), in `deps/function` | **Apron 4.07.0**; `LD_LIBRARY_PATH=<apron>/lib`; args taken from each `_fn.c`'s `// ARGS:` line |

## Resource limits
Long runs may be capped to a fraction of the machine (e.g. ~80% CPU/memory), for example:
```
systemd-run --user --scope -p CPUQuota=640% -p MemoryMax=18000M -p MemorySwapMax=0 <cmd>
```
The reproduction driver also terminates the whole process group on timeout.

## Reproduction scripts (`scripts/`)
- `run_benchmark_suites.py`: runs DrNLA over the classic and real-world suites, and T2 and FuncTion over
  the classic suites. T2 and FuncTion use the committed `_lia` inputs, or the hand-validated `_manlia`
  inputs when there is no `_lia` file; missing inputs are reported as `NA`. Each call is limited to
  120 s, so long FuncTion runs (`dijkstra2` to `dijkstra5`) stop earlier than in the paper's tables, with
  the same unknown result; resumable via `results/benchmark-results.csv`.
- `regression_diff.py`: diffs result cells against the committed `ddr-*.tex` and
  `improvements-*-t2-function.tex`; writes `results/regression-report.md`.
- `run_reach_ctx.py`: the reachability with/without-context experiment
  (same Ultimate 0.2.2 under Java 11). Needs `reach-ctx-inputs/` from the Zenodo artifact.
- `run_t2_diverse.sh`, `run_function_diverse.py`: T2 and FuncTion over `ctl-diverse`.

## Path overrides
The drivers use the paths above by default. Set these variables if your layout differs:

| Variable | Meaning | Default |
|---|---|---|
| `DRNLA_REPO` | holds `benchmarks/`, `deps/T2`, `deps/function` | repository root |
| `DRNLA_WT` | holds `src/` and `deps/UAutomizer-linux-0.2.2` | repository root |
| `DIG_ROOT` | DIG checkout | `deps/dig` |
| `DRNLA_VENV` | Python 3.12 interpreter | `.venv-dig/bin/python` |
| `JAVA11_BIN` | directory with the Java 11 `java` | `/usr/lib/jvm/java-11-openjdk-amd64/bin` |
| `APRON_LIB` | Apron shared libraries | `~/.opam/4.07.0/share/apron/lib` |
