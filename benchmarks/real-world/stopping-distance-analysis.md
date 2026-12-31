# Stopping-Distance Benchmark: ddr Analysis

## Program

`stopping-distance-valid.c` — autonomous vehicle stopping distance with risk budget.

- NLA condition: `v*v + 4*v > 21`, factors as `(v+7)(v-3) > 0`
- Expected linear replacement: if-side `v >= 4 || v <= -8`, else-side `-7 <= v <= 3`
- CTL property: `AG(varUnsafe != 1 || EF(varSafe == 1))`

## Issue: CIL Hoisting vs Ultimate Validation Mismatch

The original program had `v = __VERIFIER_nondet_int()` **inside** the loop, so `v`
gets a fresh nondeterministic value each iteration.

CIL instrumentation hoists `__VERIFIER_nondet_int()` calls to function parameters,
making `v` fixed for the entire execution. This creates a mismatch:

| Component | Model of `v` | Consequence |
|-----------|-------------|-------------|
| CIL/DIG (dynamic) | Fixed per execution | Every iteration takes the same branch |
| Ultimate (static validation) | Fresh nondet per iteration | Different branches across iterations |

### How the mismatch causes failure

1. **DIG** learns invariants involving auxiliary variables (`varSafe`, `varUnsafe`,
   `safetyBudget`) that are only constant because `v` is fixed. For example, DIG learns
   `varSafe == 0` as part of the if-side condition, since when `v` is fixed and NLA is
   true, varSafe is always 0 at the check point.

2. **Ultimate** validates on the original program where `v` varies. It finds a
   **two-iteration counterexample**: iteration 1 with `v=0` (else-branch, sets
   `varSafe=1`), then iteration 2 with `v=-8` (if-branch, but `varSafe=1` breaks
   the learned condition `0 >= varSafe`).

3. **DYGENERALIZE** tries to generalize this two-iteration trace using a single `v0`
   variable (matching CIL's hoisted model). The formula requires both
   `Not(v0*v0 + 4*v0 > 21)` (iteration 1) and `v0*v0 + 4*v0 > 21` (iteration 2) —
   contradictory for the same `v0`. Result: **UNSAT assertion failure**.

## Fix

Move `v = __VERIFIER_nondet_int()` **before** the loop, matching the pattern used by
all existing ctl-diverse benchmarks. This makes CIL hoisting a no-op (v is already set
once), so DIG and Ultimate agree on v being fixed.

```c
int main() {
    int v, safetyBudget;
    v = __VERIFIER_nondet_int();
    safetyBudget = __VERIFIER_nondet_int();
    ...
    while (safetyBudget > 0) {
        safetyBudget = safetyBudget + 1;
        // v is fixed — no assignment here
        if (v*v + 4*v > 21) { ... }
    }
}
```

## ddr Result

After the fix, ddr converges in **8 refinement iterations** (300s) to an **exact** result.

### Raw output

**If-side** (`vtrace_if_44`):

```
((((((((((-(v) + varSafe) <= -(4))
  || ((0 == varSafe) && (0 == varUnsafe) && (0 >= varUnsafe)
      && ((v - varUnsafe) <= -(8)) && (0 >= (varSafe - varUnsafe))
      && (0 >= (-(varSafe) - varUnsafe)) && (3 >= (safetyBudget + varSafe))
      && ((-(safetyBudget) + varUnsafe) <= -(2))))
  || ((0 == varSafe) && (0 == varUnsafe) && (0 >= varSafe)
      && (0 >= -(varSafe)) && (6 >= safetyBudget)
      && ((safetyBudget + v) <= -(5)) && (0 >= (varSafe - varUnsafe))
      && (0 >= (-(varSafe) + varUnsafe))
      && ((-(safetyBudget) - varUnsafe) <= -(4))))
  || ((0 == varSafe) && (0 == varUnsafe) && (0 >= varUnsafe)
      && ((v + varUnsafe) <= -(8)) && ((safetyBudget + v) <= -(1))
      && (0 >= (varSafe - varUnsafe)) && (0 >= (-(varSafe) - varUnsafe))
      && ((-(safetyBudget) - varSafe) <= -(4))
      && (21 >= (safetyBudget + varUnsafe))))
  || ((0 == varSafe) && (0 == varUnsafe) && (v <= -(8))
      && (0 >= -(varSafe)) && (24 >= (safetyBudget + v))
      && (0 >= (varSafe - varUnsafe)) && (0 >= (varSafe + varUnsafe))
      && ((-(safetyBudget) - varSafe) <= -(8))))
  || ((0 == varSafe) && (0 == varUnsafe) && ((v + varSafe) <= -(8))
      && (0 >= (varSafe + varUnsafe))
      && ((-(safetyBudget) - v) <= -(25))
      && (0 >= (varSafe - varUnsafe)) && (0 >= (-(varSafe) + varUnsafe))
      && (0 >= (-(varSafe) - varUnsafe))))
  || ((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
      && (0 >= -(varSafe)) && ((v - varUnsafe) <= -(9))
      && (22 >= (safetyBudget + v)) && (31 >= (safetyBudget + varSafe))
      && ((-(safetyBudget) + varUnsafe) <= -(1))))
  || ((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
      && (0 >= -(varSafe)) && (23 >= (safetyBudget + v))
      && ((-(safetyBudget) - varSafe) <= -(31))))
  || ((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
      && (0 >= -(varSafe)) && ((v + varUnsafe) <= -(7))
      && ((-(safetyBudget) - v) <= -(24))))
```

**Else-side** (`vtrace_else_44`):

```
(3 >= (v - varSafe))
  && !(((0 == varSafe) && (0 == varUnsafe) && (0 >= varUnsafe)
        && ((v - varUnsafe) <= -(8)) && (0 >= (varSafe - varUnsafe))
        && (0 >= (-(varSafe) - varUnsafe)) && (3 >= (safetyBudget + varSafe))
        && ((-(safetyBudget) + varUnsafe) <= -(2))))
  && !(((0 == varSafe) && (0 == varUnsafe) && (0 >= varSafe)
        && (0 >= -(varSafe)) && (6 >= safetyBudget)
        && ((safetyBudget + v) <= -(5)) && (0 >= (varSafe - varUnsafe))
        && (0 >= (-(varSafe) + varUnsafe))
        && ((-(safetyBudget) - varUnsafe) <= -(4))))
  && !(((0 == varSafe) && (0 == varUnsafe) && (0 >= varUnsafe)
        && ((v + varUnsafe) <= -(8)) && ((safetyBudget + v) <= -(1))
        && (0 >= (varSafe - varUnsafe)) && (0 >= (-(varSafe) - varUnsafe))
        && ((-(safetyBudget) - varSafe) <= -(4))
        && (21 >= (safetyBudget + varUnsafe))))
  && !(((0 == varSafe) && (0 == varUnsafe) && (v <= -(8))
        && (0 >= -(varSafe)) && (24 >= (safetyBudget + v))
        && (0 >= (varSafe - varUnsafe)) && (0 >= (varSafe + varUnsafe))
        && ((-(safetyBudget) - varSafe) <= -(8))))
  && !(((0 == varSafe) && (0 == varUnsafe) && ((v + varSafe) <= -(8))
        && (0 >= (varSafe + varUnsafe))
        && ((-(safetyBudget) - v) <= -(25))
        && (0 >= (varSafe - varUnsafe)) && (0 >= (-(varSafe) + varUnsafe))
        && (0 >= (-(varSafe) - varUnsafe))))
  && !(((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
        && (0 >= -(varSafe)) && ((v - varUnsafe) <= -(9))
        && (22 >= (safetyBudget + v)) && (31 >= (safetyBudget + varSafe))
        && ((-(safetyBudget) + varUnsafe) <= -(1))))
  && !(((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
        && (0 >= -(varSafe)) && (23 >= (safetyBudget + v))
        && ((-(safetyBudget) - varSafe) <= -(31))))
  && !(((0 == varSafe) && (0 == (varUnsafe - 1)) && (0 >= varSafe)
        && (0 >= -(varSafe)) && ((v + varUnsafe) <= -(7))
        && ((-(safetyBudget) - v) <= -(24))))
```

### Why auxiliary variables appear

CIL passes all in-scope variables to vtrace:
`vtrace_if_44(v, safetyBudget, varUnsafe, varSafe)`. DIG learns invariants over all 4
variables, and the unsatcore includes conditions on auxiliary variables. The negative
root (`v <= -8`) is discovered incrementally across refinement iterations, each
discovering it for a different `safetyBudget` range.

## Limitation: CTL Becomes Trivial With Fixed v

Moving `v` before the loop changes the program semantics:

| | Original (v inside loop) | Fixed (v before loop) |
|--|---|---|
| Speed per cycle | Fresh nondet each iteration | Same constant for all iterations |
| Loop behavior | Mix of safe/unsafe cycles | Always-safe OR always-unsafe |
| Budget dynamics | Fluctuates (recovers on safe, depletes on unsafe) | Monotone (only grows or only shrinks) |
| Real-world model | Vehicle driving through varying conditions | "What happens at one fixed speed?" |

The CTL property `AG(varUnsafe != 1 || EF(varSafe == 1))` becomes trivial:

- **NLA true** (v >= 4 or v <= -8): varUnsafe is always 1, loop always terminates,
  then varSafe = 1. The property holds by loop termination alone — the risk budget
  recovery mechanism never activates.
- **NLA false** (-7 <= v <= 3): varUnsafe is never 1. The property holds vacuously
  because the antecedent `varUnsafe == 1` is never true.

The fixed program correctly demonstrates the **NLA-to-LIA replacement**, but the
**CTL property loses its real-world meaning**.

## Z3 Verification: Equivalence Under Reachable States

The complex disjunction reduces to simple v-bounds when restricted to reachable program
states at the NLA check point.

### Method

To check equivalence `A ≡ B`, we check two implications by contradiction:

1. `A ∧ ¬B` is UNSAT → proves A ⟹ B
2. `B ∧ ¬A` is UNSAT → proves B ⟹ A

Concretely, for the if-side (A = ddr's 9-disjunct condition, B = `v >= 4 || v <= -8`):

```
Check 1: solver.add(if_side, reachable, Not(v >= 4 || v <= -8))  → UNSAT
Check 2: solver.add(v >= 4, reachable, Not(if_side))             → UNSAT
Check 3: solver.add(v <= -8, reachable, Not(if_side))            → UNSAT
```

The **reachability constraints are critical** — they encode the program context at the
NLA check point. Without them, Z3 finds spurious counterexamples (e.g., `varSafe = -10,
v = -6`) that satisfy the ddr conditions but violate the simple v-bounds. These variable
assignments are unreachable in the actual program because `varSafe` can only be 0 or 1,
`varUnsafe` can only be 0 or 1, and `safetyBudget >= 2` at the check point.

### Reachable states at the NLA check (after `safetyBudget++`)

Since `v` is fixed, every iteration takes the same branch:

| State | When | varSafe | varUnsafe | safetyBudget |
|-------|------|---------|-----------|--------------|
| A (1st iter) | Always | 0 | 0 | >= 2 |
| B (subsequent, NLA true) | v >= 4 or v <= -8 | 0 | 1 | >= 2 |
| C (subsequent, NLA false) | -7 <= v <= 3 | 1 | 0 | >= 2 |

### Z3 checks (all pass)

| Check | Statement | Result |
|-------|-----------|--------|
| 1 | if-side ∧ reachable(NLA-true) => v>=4 ∨ v<=-8 | PASS |
| 2 | v>=4 ∧ reachable(NLA-true) => if-side | PASS |
| 3 | v<=-8 ∧ reachable(NLA-true) => if-side | PASS |
| 4 | else-side ∧ NLA-false ∧ reachable(NLA-false) => -7<=v<=3 | PASS |
| 5 | -7<=v<=3 ∧ reachable(NLA-false) => else-side | PASS |
| 6 | v=4 satisfies if-side (boundary) | PASS |
| 7 | v=-8 satisfies if-side (boundary) | PASS |
| 8 | v=3 satisfies else-side (boundary) | PASS |
| 9 | v=-7 satisfies else-side (boundary) | PASS |

### Conclusion

Under reachable program states:

```
if-side  ≡  v >= 4  ∨  v <= -8     (exact)
else-side ≡  -7 <= v <= 3           (exact)

NLA: v² + 4v > 21  ⟺  (v+7)(v-3) > 0
```

The ddr result is **exact** (`rExact`): the linear over-approximation has no gap with
the linear under-approximation, matching the true integer NLA boundary.

## CTL Property Verification

Property: `AG(varUnsafe != 1 || EF(varSafe == 1))`
Meaning: whenever unsafe braking is detected, safe shutdown is eventually reachable.

After moving `v` before the loop, `v` is fixed for all iterations. Since every iteration
takes the same branch, there are three cases:

| Case | Condition | Loop behavior | varUnsafe | CTL holds? |
|------|-----------|---------------|-----------|------------|
| NLA true | v >= 4 or v <= -8 | Terminates (safetyBudget decreases by 3/iter) | 1 in loop | Yes: loop exits, then varSafe = 1 |
| NLA false | -7 <= v <= 3 | Non-terminating (safetyBudget increases by 1/iter) | always 0 | Yes: varUnsafe != 1, premise false |
| No loop | safetyBudget <= 0 | Skipped | 0 | Yes: varSafe = 1 after loop |

- **NLA true**: every iteration sets varUnsafe = 1, but safetyBudget drops by 3 per
  iteration (net +1 then -4). The loop terminates after at most
  ceil(safetyBudget_init / 3) iterations, then `varSafe = 1` is set after the loop.
  So from any state where varUnsafe = 1, EF(varSafe == 1) holds via loop exit.

- **NLA false**: varUnsafe is never 1 (else-branch sets varUnsafe = 0). The antecedent
  `varUnsafe == 1` is never true, so `AG(varUnsafe != 1 || ...)` = `AG(true)`. The
  non-terminating loop is not a problem — the property holds vacuously on all states.

- **safetyBudget <= 0**: loop body never executes. Program goes directly to
  `varSafe = 1; varUnsafe = 0;`. Property holds trivially.

**Conclusion**: the CTL property `AG(varUnsafe != 1 || EF(varSafe == 1))` is valid for
all nondeterministic inputs (v, safetyBudget).

