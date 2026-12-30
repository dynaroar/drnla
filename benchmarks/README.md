# CTL Non-linear Arithmetic Benchmarks

Benchmarks for evaluating DrNLA's NLA→LIA rewriting and the downstream CTL
verification it enables. All programs combine **non-linear integer arithmetic**
(polynomial loop/branch guards) with **branching-time (CTL) properties**, not
LTL. See `../scripts/README.md` for how the suites map onto the paper's tables.

## Suites

| Directory | # benchmarks | Origin and properties |
|---|---|---|
| `ctl-svcomp/` | 56 | NLA integer programs adapted from the SV-COMP `nla-digbench` suite (e.g. `bresenham`, `cohencu`, `dijkstra`, `egcd`, `geo`, `ps`, `sqrt`), paired with `EF(p=0) ∧ EF(p=1)` properties. |
| `ctl-pldi13small-{nla,nla-rest,nlas}/` | 26 | The widely used CTL benchmark suite of Cook & Koskinen (2013), augmented with non-linear loop computations to exercise the interaction between temporal operators and non-linear termination guards. |
| `ctl-multi/` | 10 | Handcrafted quadratic/cubic guard programs (`if`, `if-cubic`, `square-loop`, `while`, `while-cubic`) whose equivalent LIA guards require non-trivial disjunctions of linear inequalities. |
| `real-world/` | 10 | Physics, control, robotics, embedded, and CAD kernels (e.g. `projectile`, `coolant-controller`): 5 programs with NLA loop guards under `AF(p>0)`, 5 with NLA branch guards under `EF(p=0) ∧ EF(p=1)`. |
| `ctl-diverse/` | 320 | A downstream-verification stress suite: the 16 NLA programs from `ctl-svcomp` (11) and `ctl-multi` (5), each paired with 10 diverse CTL properties in valid (`-T`) and invalid (`-F`) variants (16 × 10 × 2). Their NLA→LIA rewrites coincide with the source suites. |

Each `.c` file ships alongside generated variants (`_lia` for rewrites validated by Ultimate,
`_manlia` for rewrites validated by hand, `_fn` for FuncTion, `_validate`, …),
so the on-disk file counts exceed the benchmark counts above.

## Running

The paper's tables are reproduced by the drivers in `../scripts/`. The original Perl harness is also included:

```
./run ctl-multi run ddr
```
