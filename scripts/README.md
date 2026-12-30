# Reproduction scripts

Drivers for reproducing the paper's evaluation tables (oopsla26). Run them from
the repository root, e.g. `./scripts/run_ddr.sh`. All regenerable outputs are
written under `scripts/out/` (git-ignored).

Prerequisites and the exact pinned tool versions are in `../REPRODUCE.md` and
`../reproduce/MANIFEST.md` (DIG `a6a4d04` in `deps/dig`, Ultimate 0.2.2 in
`deps/UAutomizer-linux-0.2.2`, T2 in `deps/T2`, FuncTion in `deps/function`, and
the Python 3.12 environment). For regenerating the paper's tables, prefer the
drivers under `../reproduce/scripts/`.

## Table 1 — DrNLA rewrite

Canonical path (all core CTL suites):

```bash
cd benchmarks && make run      # ./run <suite> run ddr  over ctl-svcomp, ctl-multi,
                               # ctl-pldi13small-nla, ctl-pldi13small-nla-rest
```

Curated "exact" subset used for the extended tables:

```bash
./scripts/copy_exact.sh        # benchmarks/results/ddr-*.tex + suites
                               #   -> scripts/out/exact-benchmarks/
./scripts/run_ddr.sh [timeout] [refine]
                               #   -> scripts/out/exact-benchmarks/ddr-results/
```

## Table 2 — Enabling T2 and FuncTion (ctl-diverse + real-world)

```bash
./scripts/gen_ctl_diverse.py   # (re)generate benchmarks/ctl-diverse/ (committed)
./scripts/run_t2_diverse.sh [timeout]
                               #   -> scripts/out/t2_diverse_results.csv
```

## Table 3 — Ultimate reachability, context vs no-context

Depends on `run_ddr.sh` having produced `ddr-results` first.

```bash
./scripts/gen_noctx.py         # add *_noctx.c variants under scripts/out/...
./scripts/run_reach.sh [timeout]
                               #   -> scripts/out/reach-results.md
```

## Helpers

- `run_native_production.sh [outdir] [workers]` — CIL-free native rewrite rerun
  over the exact subset + real-world.
- `cross_check_ctl.py` — validates `//CTL` comments against `.prop` files across
  the ctl-svcomp, ctl-multi, ctl-pldi13small-nla, and ctl-diverse suites.

## Benchmark suites kept for reproduction

`ctl-svcomp`, `ctl-multi`, `ctl-pldi13small-nla`, `ctl-pldi13small-nla-rest`,
`ctl-pldi13small-nlas`, `ctl-diverse`, and `real-world`.
