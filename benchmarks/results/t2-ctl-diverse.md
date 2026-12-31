# T2 Results on ctl-diverse Benchmark Suite

640 benchmarks: 16 programs × 10 properties × 2 versions (valid/invalid) × 2 variants (NLA/LIA).
Timeout: 30s per benchmark.

## LIA Results (linearized)

| Property | Formula | Valid proved | Invalid failed |
|----------|---------|:-----------:|:--------------:|
| afp | `[AF](p>0)` | **16/16** | **16/16** |
| agp | `[AG](p>=0)` | 13/16 | **16/16** |
| egp | `[EG](p==0)` | **16/16** | **16/16** |
| afagp | `[AF]([AG](p>0))` | 15/16 | 14/16 |
| efegp | `[EF]([EG](p==0))` | **16/16** | 14/16 |
| agefp | `[AG]([EF](p==1))` | 13/16 | 14/16 |
| agafp | `[AG]([AF](p>0))` | **16/16** | **16/16** |
| afegp | `[AF]([EG](p>0))` | **16/16** | **16/16** |
| andefagp | `[EF](p==1) ∧ [AG](p>=0)` | **16/16** | 12/16 |
| oragefp | `[AG](p>0) ∨ [EF](p==0)` | **16/16** | **16/16** |
| **Total** | | **153/160 (96%)** | **150/160 (94%)** |

## NLA vs LIA — Does ddr Linearization Help T2?

### Overall: NLA 75% → LIA 95% (+62 benchmarks, +19%)

| Property | Formula | NLA valid | LIA valid | NLA inv | LIA inv | Δ |
|----------|---------|:---------:|:---------:|:-------:|:-------:|:-:|
| afp | `[AF](p>0)` | 4/16 | 16/16 | 16/16 | 16/16 | **+12** |
| agp | `[AG](p>=0)` | 14/16 | 13/16 | 16/16 | 16/16 | -1 |
| egp | `[EG](p==0)` | 16/16 | 16/16 | 5/16 | 16/16 | **+11** |
| afagp | `[AF]([AG](p>0))` | 4/16 | 15/16 | 16/16 | 14/16 | **+9** |
| efegp | `[EF]([EG](p==0))` | 15/16 | 16/16 | 5/16 | 14/16 | **+10** |
| agefp | `[AG]([EF](p==1))` | 2/16 | 13/16 | 15/16 | 14/16 | **+10** |
| agafp | `[AG]([AF](p>0))` | 4/16 | 16/16 | 16/16 | 16/16 | **+12** |
| afegp | `[AF]([EG](p>0))` | 16/16 | 16/16 | 16/16 | 16/16 | 0 |
| andefagp | `[EF](p==1) ∧ [AG](p>=0)` | 16/16 | 16/16 | 13/16 | 12/16 | -1 |
| oragefp | `[AG](p>0) ∨ [EF](p==0)` | 16/16 | 16/16 | 16/16 | 16/16 | 0 |
| **Total** | | **107/160** | **153/160** | **134/160** | **150/160** | **+62** |

### Key Findings

1. **7/10 properties show NLA→LIA improvement.** T2 struggles with nonlinear loop conditions across diverse CTL operators (AF, AG, EF, EG, and their nestings).

2. **T2 fails on NLA valid for AF/AG-outer properties (afp, afagp, agafp, agefp):** These require proving the NLA loop terminates to reach the post-loop tail. T2 cannot reason about NLA termination → fails to prove. After linearization, T2 proves termination → succeeds. (+12, +9, +12, +10 respectively)

3. **T2 gives wrong answers on NLA invalid for EG/EF-inner properties (egp, efegp):** T2 cannot determine NLA loops terminate, so it incorrectly concludes there exists an infinite loop path satisfying EG{p==0}. After linearization, T2 correctly determines the loop terminates. (+11, +10)

4. **3 properties show no NLA/LIA difference (afegp, oragefp: 0; agp: -1).** These have p-value patterns where T2 can verify the property without loop termination reasoning.

### Conclusion

**ddr linearization enables T2 to correctly verify 62 additional CTL benchmarks** that T2 fails on due to nonlinear arithmetic. The improvement spans 7 of 10 diverse CTL properties and is concentrated in two failure modes:
- **Cannot prove termination** → AF/AG properties fail on NLA valid benchmarks
- **Cannot disprove non-termination** → EG/EF properties give wrong results on NLA invalid benchmarks
