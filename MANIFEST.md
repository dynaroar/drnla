# Reproduction environment manifest — oopsla benchmark suites (DrNLA ddr + T2/FuncTion)

Pinned 2026-10. Host: **Ubuntu 22.04.5 LTS** (kernel 5.15.0-185-generic), x86-64,
**Intel Core i7-8550U** (4 physical cores / 8 threads, up to 4.0 GHz), 31 GiB RAM.
All runs capped at ~80% CPU+mem via `systemd-run --user --scope` (see below).
Benchmarks/scripts live on the DrNLA **dev** branch; the reproduction uses
a worktree with the shared `deps/` tool binaries symlinked in.

## Core tool

| Component | Version / commit | Notes |
|---|---|---|
| DrNLA (`drnla.py`) | DrNLA **dev** branch | with one reverted regression (see below) |
| DIG | **a6a4d04** (2022-05-21) | the only version satisfying all three drnla expectations |
| DIG OCaml instrumenter | `instr.exe` built from `EXTERNAL_FILES/develop.zip` (CIL) | built under **OCaml 4.05.0** opam switch |
| dyn_instr | **6e3fe9a** (2022-06-30) | prebuilt `instr.exe` |
| Python (DIG venv) | **3.12.13** | `.venv-dig` |
| — numpy | 1.26.4 | |
| — sympy | 1.13.1 | |
| — z3-solver | 4.13.0.0 | |
| — beartype | 0.22.9 | |
| — lark | 1.3.1 | |
| — pycparser | 3.0 | (unused by a6a4d04's OCaml instr path) |

## OS and build toolchain

| Component | Version | Notes |
|---|---|---|
| OS | Ubuntu 22.04.5 LTS | kernel 5.15.0-185-generic, x86-64 |
| gcc | **11.4.0** (Ubuntu 11.4.0-2ubuntu1~20.04) | compiles DIG's instrumented C for trace generation |
| binutils `as` | **2.38** | the assembler that rejects the instrumenter's `__asm__("booo_exp(...)")` sentinel on `egcd3-F` (the sole 91/92 residual) |
| OCaml | **4.05.0** (opam switch) | used only to build DIG's CIL `instr.exe` |
| CIL | `develop.zip` (2016 snapshot, in `deps/dig/EXTERNAL_FILES/`) | source for `instr.exe` |
| Java | OpenJDK **11.0.31** | runs Ultimate 0.2.2 (ddr + reach-ctx) |
| mono | **6.8.0.105** | runs T2 |
| Apron | **4.07.0** (opam switch) | FuncTion's numerical domains |

### DIG version rationale
`a6a4d04` is the unique version meeting three simultaneous drnla requirements:
1. `writeresults` emits `f"{inv} {deg}"` — `dynamic.py:get_invars` keeps only
   degree-1 invariants via `if inv[-1]=="1"`. (`4ee9b94` emits plain `inv` → SyntaxError.)
2. `SymStates.mmaximize` exists (the widen refinement path). (`163aa36` lacks it.)
3. OCaml `instr.exe` instrumentation (pre-pycparser, before 2023-02).

**Import-path note:** drnla imports `SymStates` from `deps/dig/src`, so the
`deps/dig` symlink itself (not just `DIG_HOME`) must point at the a6a4d04 worktree.

### Dev-branch regression reverted for faithful reproduction
Commit `8bc9dd0` changed `src/utils/cparser.py` nondet handling from
`-> trans_true` to `-> trans_nondet_assign`, which registered unconstrained
nondet inputs as cex vars → Z3 model `None` → DIG crash on cex-generalization
benchmarks (neg-* pldi). Reverted on the worktree:
`sed -i 's/nondet_call -> trans_nondet_assign/nondet_call -> trans_true/'`
(keeps the added RAND token + MOD grammar). Confirmed: neg-afagp reproduces exact/invalid.

## Downstream verifiers

| Component | Version | Invocation |
|---|---|---|
| Ultimate Automizer | **0.2.2**, launcher `equinox.launcher_1.5.800` | under **Java 11** (11.0.31). Single version for **both** ddr static validation and the reach-ctx experiment (settings.py pins this launcher; the reach-ctx result cells are identical under it). |
| T2 | `deps/T2` commit **10f1373** (2018-02-12) | `mono` **6.8.0.105**: `mono src/bin/Debug/T2.exe -input_t2 <f.t2> -CTL "<prop>"` |
| FuncTion | `deps/function/function` (binary mtime 2023-03-09) | `LD_LIBRARY_PATH=~/.opam/4.07.0/share/apron/lib`; **Apron 4.07.0**; args from each `_fn.c`'s `// ARGS:` line |

## Resource cap (per host-safety policy)
`systemd-run --user --scope -p CPUQuota=640% -p MemoryMax=18000M -p MemorySwapMax=0`
(MemoryMax lowered 25000M→18000M after an earlier run accumulated memory; the
reproducer also kills the whole process group on timeout via `start_new_session`
+ `os.killpg(SIGKILL)`.)

## Scripts
- `reproduce-master/run_benchmark_suites.py` — Python port of Perl `run` + `Parsers.pm`
  (ddr + T2 + FuncTion over the 5 classic suites). Resumable CSV `results/benchmark-results.csv`.
- `reproduce-master/regression_diff.py` — diffs result cells vs committed `ddr-*.tex`
  and `improvements-*-t2-function.tex`; writes `results/regression-report.md`.
- `reproduce-reach-ctx/run_reach_ctx.py` — reach-ctx experiment (same Ultimate 0.2.2, Java 11).
