# Reproduction scripts

Drivers for the paper's evaluation tables. Pinned tool versions are in
[`../MANIFEST.md`](../MANIFEST.md). The scripts expect DIG in `deps/dig`, Ultimate in
`deps/UAutomizer-linux-0.2.2`, T2 in `deps/T2`, FuncTion in `deps/function`, and a
Python 3.12 environment in `.venv-dig` (or set `DRNLA_VENV`).

For a ready-made environment, build the Docker image with `make image` in the repository root.

| Paper table | Suites | Command | Main script |
|---|---|---|---|
| Table 3 (DrNLA rewriting) | `ctl-svcomp`, `ctl-pldi13small-{nla,nla-rest,nlas}`, `ctl-multi`, `real-world` | `make rewrite` | `run_benchmark_suites.py` |
| Table 4 (T2 and FuncTion) | the same suites without `real-world` | `make verifiers` | `run_benchmark_suites.py`, `rerun_t2fn.py` |
| Table 5 (diverse CTL properties) | `ctl-diverse` | `make diverse` | `run_t2_diverse.sh`, `run_function_diverse.py` |
| Table 6 (reachability with context) | `reach-ctx-inputs/` | `make context` | `run_reach_ctx.py` |

All scripts:

| Script | Purpose |
|---|---|
| `run_benchmark_suites.py` | DrNLA rewrite, plus T2 and FuncTion on the original and linearized programs; resumable |
| `clean_validated_logged.py` | clean, logged reruns of the validated rewrites |
| `rerun_t2fn.py` | rerun T2 and FuncTion only, for timings |
| `run_t2_diverse.sh` | T2 over `ctl-diverse` |
| `run_function_diverse.py` | FuncTion over `ctl-diverse` |
| `run_reach_ctx.py` | reachability with and without context; uses `reach-ctx-inputs/` |
| `gen_tex.py` | generate the LaTeX tables |
| `regression_diff.py` | compare reproduced results with the tables in `benchmarks/results/` |
| `gen_ctl_diverse.py` | regenerate `benchmarks/ctl-diverse/` |
| `cross_check_ctl.py` | check `//CTL` comments against the `.prop` files |
| `reproduce-all.sh` | Docker entrypoint; uses the container paths `/opt/drnla` and `/work/out` |
