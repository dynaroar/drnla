# Reproduction scripts

Drivers for the paper's evaluation tables. Pinned tool versions are in
[`../MANIFEST.md`](../MANIFEST.md). The scripts expect DIG in `deps/dig`, Ultimate in
`deps/UAutomizer-linux-0.2.2`, T2 in `deps/T2`, FuncTion in `deps/function`, and a
Python 3.12 environment in `.venv-dig` (or set `DRNLA_VENV`).

For a ready-made environment, use the Docker artifact:
<https://doi.org/10.5281/zenodo.23650588>.

| Script | Purpose |
|---|---|
| `run_benchmark_suites.py` | DrNLA rewrite, plus T2 and FuncTion on the original and linearized programs; resumable |
| `clean_validated_logged.py` | clean, logged reruns of the validated rewrites |
| `rerun_t2fn.py` | rerun T2 and FuncTion only, for timings |
| `run_t2_diverse.sh` | T2 over `ctl-diverse` |
| `run_function_diverse.py` | FuncTion over `ctl-diverse` |
| `run_reach_ctx.py` | reachability with and without context; needs `reach-ctx-inputs/` from the Docker artifact |
| `gen_tex.py` | generate the LaTeX tables |
| `regression_diff.py` | compare reproduced results with the tables in `benchmarks/results/` |
| `gen_ctl_diverse.py` | regenerate `benchmarks/ctl-diverse/` |
| `cross_check_ctl.py` | check `//CTL` comments against the `.prop` files |
| `reproduce-all.sh` | Docker entrypoint; uses the container paths `/opt/drnla` and `/work/out` |
