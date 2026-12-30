# Real-World NLA Programs with CTL Properties

Programs that model physical events, control systems, and scientific computations contain nonlinear integer arithmetic (NLA). Existing branching-time verifiers (e.g., T2) cannot handle these. The ddr algorithm discovers polynomial invariants and rewrites NLA conditions into linear integer arithmetic (LIA), enabling CTL verification.

All examples are in `benchmarks/real-world/` and were run with `drnla.py --prop termination --refine 12`. The per-program timings and iteration counts below are illustrative figures from an exploratory run; the authoritative results are the paper's tables and appendix.

---

## Examples 1–5: Loop-Guard NLA (invariant reduces to counter bound)

### 1. Projectile Trajectory (Physics/Games)
**Source:** [MTU CS201](https://pages.mtu.edu/~shene/COURSES/cs201/NOTES/chap02/projectile.html) — `Y = V*T - g*T²/2`

| NLA | `3*t*t - h + c <= k` | Invariant: `3t² - h == 0` |
|-----|---------------------|----------------------------|
| ddr | **rExact**, 2 iterations, 69s | `t >= k` (exit) / `t < k` (continue) |

### 2. Squared Error Accumulator (PID/Control)
**Source:** [Rosetta Code](https://rosettacode.org/wiki/Sum_of_squares), [Swedish Embedded Control](https://github.com/swedishembedded/control)

| NLA | `err*err + err - 2*err_sq + c < k` | Invariant: `err² + err - 2·err_sq == 0` |
|-----|-------------------------------------|------------------------------------------|
| ddr | rApproximate, 2 iterations, 102s | conjunction of `p`, `err`, `k` bounds |

### 3. Distance Estimation (Robotics/IoT)
**Source:** [TI Tiva-C isqrt](https://github.com/yuvadm/tiva-c/blob/master/utils/isqrt.c), [Sensor Fusion](https://github.com/ser94mor/sensor-fusion)

| NLA | `x*x + x - 2*dist + c < k` | Invariant: `x² + x - 2·dist == 0` |
|-----|----------------------------|-------------------------------------|
| ddr | rApproximate, 3 iterations, 72s | `k - dist ≤ 6 ∧ c - dist ≤ 6` (conjunctive multi-variable) |

### 4. Compound Interest (Finance)
**Source:** [GitHub](https://github.com/topics/compound-interest-calculator)

| NLA | `n*n - 2*balance + n + c < k` | Invariant: `n² - 2·balance + n == 0` |
|-----|-------------------------------|---------------------------------------|
| ddr | **rExact**, 2 iterations, 72s | `n < k` (continue) / `n ≥ k` (exit) |

### 5. Population Growth (Ecology)
**Source:** [Cubic population model](https://link.springer.com/article/10.1186/s13662-021-03399-5)

| NLA | `pop*pop - pop - 2*growth + c < k` | Invariant: `pop² - pop - 2·growth == 0` |
|-----|------------------------------------|-----------------------------------------|
| ddr | **rExact**, 1 iteration, 71s | `pop < k` (continue) / `pop ≥ k` (exit) |

---

## Examples 6–10: Branch-Condition NLA (diverse linear patterns)

### 6. Collision Detection (Robotics)
**Source:** Collision detection using squared coordinate ([cplusplus forum](https://cplusplus.com/forum/general/262632/))

| NLA | `x*x > 49` (squared distance > radius²) |
|-----|------------------------------------------|
| DIG | Found `x ≥ 8` (true) / `x ≤ 7` (false) — **positive root only** |
| Static validation | **Counterexample:** `x = -2147483647` satisfies `x*x > 49` but `x ≤ 7` |
| ddr | **Timeout** — stuck in refinement trying to discover disjunction `x ≥ 8 ∨ x ≤ -8` |

### 7. ADC Sensor Calibration (Embedded)
**Source:** Quadratic calibration curve for sensor readings

| NLA | `v*v - 10*v > 24` factors as `(v-12)(v+2) > 0` |
|-----|--------------------------------------------------|
| DIG | Found `v ≥ 13` (true) / `v ≤ 12` (false) — **positive root only** |
| Static validation | Counterexample with negative v (v ≤ -3 also satisfies the condition) |
| ddr | **Timeout** — same issue: even-power NLA has two roots, DIG finds one |

### 8. Volume Threshold (CAD/3D Printing)
**Source:** Cubic volume check in manufacturing software

| NLA | `x*x*x > 64` (cubic, odd power → single root direction) |
|-----|----------------------------------------------------------|
| DIG | Found `x ≥ 5` (true) / `x ≤ 4` (false) |
| ddr | **rExact**, 1 iteration, 23s | `x ≥ 5` / `x ≤ 4` — single bound |

### 9. Motor Torque Limit (Control Systems)
**Source:** Torque is quadratic in angular velocity, `T ∝ ω²`

| NLA | `x*x - 2*x >= 63` factors as `(x-9)(x+7) ≥ 0` |
|-----|--------------------------------------------------|
| DIG | Found initial mapping for positive root |
| Static validation | Counterexample with negative x |
| ddr | **Timeout** — even-power term `x²` creates two-root disjunction |

### 10. Polynomial Checksum (Networking)
**Source:** CRC/checksum polynomial evaluation threshold

| NLA | `x*x*x*x > 256` (quartic, even power → symmetric roots) |
|-----|----------------------------------------------------------|
| DIG | Found initial mapping for positive root |
| Static validation | Counterexample with negative x |
| ddr | **Timeout** — even-power `x⁴` needs disjunction `x ≥ 5 ∨ x ≤ -5` |

---

## Summary

| # | Example | Domain | NLA | ddr | Iterations | Linear Pattern |
|---|---------|--------|-----|-----|-----------|---------------|
| 1 | projectile | Physics | `3t² - h` | **rExact** | 2 | `t < k` — counter |
| 2 | squared-error | Control | `err² + err` | rApprox | 2 | conjunction of bounds |
| 3 | distance | Robotics | `x² + x` | rApprox | 3 | `k-dist ≤ 6 ∧ c-dist ≤ 6` — conjunctive |
| 4 | compound-interest | Finance | `n² - 2·bal + n` | **rExact** | 2 | `n < k` — counter |
| 5 | population | Ecology | `pop² - pop` | **rExact** | 1 | `pop < k` — counter |
| 6 | collision-detect | Robotics | `x² > 49` | **Timeout** | — | needs `x≥8 ∨ x≤-8` (disjunction) |
| 7 | adc-calibration | Embedded | `v²-10v > 24` | **Timeout** | — | needs `v≥13 ∨ v≤-3` (asymmetric disj.) |
| 8 | volume-threshold | CAD | `x³ > 64` | **rExact** | 1 | `x ≥ 5` — single bound (odd power) |
| 9 | motor-torque | Control | `x²-2x ≥ 63` | **Timeout** | — | needs `x≥9 ∨ x≤-7` (asymmetric disj.) |
| 10 | polynomial-check | Networking | `x⁴ > 256` | **Timeout** | — | needs `x≥5 ∨ x≤-5` (symmetric disj.) |

**4 exact, 2 approximate, 4 timeout.**

### Analysis

**Exact results** (6/10 succeed): Programs where the NLA condition has a **single-direction linear candidate** — either a counter bound (`c < k`) from a zero-invariant loop guard, or a single threshold from an odd-power inequality (`x³ > C → x ≥ C'`).

**Timeouts** (4/10): All involve **even-power NLA** (`x²`, `x⁴`) in branch conditions. These have **two roots** (positive and negative), requiring a **disjunctive** linear candidate (`x ≥ A ∨ x ≤ -B`). DIG's dynamic analysis discovers only the positive root from random traces. Static validation finds a negative counterexample. The refinement loop then struggles to converge on the disjunction within the timeout. This is a known DIG limitation with symmetric/two-root NLA conditions.

**Approximate results** (2/10): Programs where DIG finds a valid but imprecise linear overapproximation. More refinement iterations might tighten these.

## References

- SV-COMP NLA benchmarks: [nla-digbench](https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks/-/tree/main/c/nla-digbench)
- Collision detection squared coordinate: [cplusplus forum](https://cplusplus.com/forum/general/262632/)
- Cubic population growth: [Springer](https://link.springer.com/article/10.1186/s13662-021-03399-5)
