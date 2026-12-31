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

## Corrected verifier inputs

Some hand-written T2 (`.t2`) and FuncTion (`_fn.c`) inputs did not match their C programs. They
were corrected after the paper's experiments, so T2 and FuncTion results for these programs can
differ from the paper. Except for the two programs below, the C programs are unchanged.

| Suite | Programs with corrected inputs |
|---|---|
| `ctl-svcomp` | `cohencu1`, `cohencu3`, `cohencu4`, `cohencu7`, `dijkstra2` to `dijkstra5`, `egcd2`, `egcd3`, `fermat1`, `geo2`, `geo3`, `prod4br`, `sqrt1` |
| `ctl-multi` | `square-loop`, `while` (also in `ctl-diverse`) |
| `ctl-pldi13small-nla` | `afagp`, `afefp`, `afegp`, `afp` |
| `ctl-pldi13small-nla-rest` | `neg-egafp`, `neg-egimpafp` |
| `ctl-pldi13small-nlas` | `afagp`, `afefp`, `neg-afefp` |

Two programs did not have the behavior that their name says. One line was changed in the C program
and in its T2 and FuncTion inputs:

| Program | Change | Reason |
|---|---|---|
| `ctl-svcomp/prod4br-nla-invalid` | final `p = a+b` is now `p = a+b+1` | `p` could reach 0, so the property held |
| `ctl-pldi13small-nla-rest/neg-afegp-nla-valid` | `p = 1` after the first loop is now `p = 0` | `p` stayed 1 forever, so the property did not hold |

Linearized T2 and FuncTion inputs were added for `ctl-svcomp/prodbin` (`_manlia`), from the rewrite
in `results/ddr-ctl-svcomp.tex`.

The T2 inputs of `dijkstra2` to `dijkstra5` now start with `assume(q <= n)`, the same precondition
as their FuncTion inputs. The tables in `results/` show the results on the corrected inputs.
