# Real-world NLA programs with CTL properties

Kernels that model physical events, control systems and scientific computations with
nonlinear integer arithmetic. The paper evaluates the 10 programs below, run with
`drnla.py --prop termination --refine 16`. Other programs in this directory are exploratory
and are not part of the paper's results.

## Results

From the paper's appendix (`../results/ddr-real-world.tex`). *Exact* rewrites are validated
by Ultimate; *approximate* rewrites were validated by hand. Totals: 7 exact, 3 approximate.

| Program | Domain | NLA guard | Result | Time (s) | Iterations |
|---|---|---|---|---:|---:|
| `projectile` | Physics | `t*t - 2*h <= k` | exact | 35.0 | 2 |
| `compound-interest` | Finance | `n*n - 2*balance < k` | exact | 14.9 | 1 |
| `population` | Ecology | `pop*pop - 2*growth <= k` | exact | 35.1 | 2 |
| `squared-error` | Control | `err*err + err - 2*err_sq < k` | approximate | 288.1 | 16 |
| `distance` | Robotics | `x*v - 2*dist <= k` | approximate | 31.8 | 1 |
| `volume-threshold` | CAD | `x*x*x > 64` | exact | 13.7 | 1 |
| `collision-detect` | Robotics | `x*x > 49` | exact | 134.0 | 7 |
| `adc-calibration` | Embedded | `v*v - 10*v > 24` | exact | 63.8 | 4 |
| `motor-torque` | Control | `x*x - 2*x >= 63` | exact | 84.7 | 4 |
| `polynomial-check` | Networking | `x*x*x*x > 256` | approximate | 290.0 | 16 |

The first five have the guard on a loop and the property `AF(p>0)`. The other five have it on
a branch and the property `EF(p=0) && EF(p=1)`.

## Sources

- `projectile`: [MTU CS201](https://pages.mtu.edu/~shene/COURSES/cs201/NOTES/chap02/projectile.html)
- `squared-error`: [Rosetta Code](https://rosettacode.org/wiki/Sum_of_squares), [Swedish Embedded Control](https://github.com/swedishembedded/control)
- `distance`: [TI Tiva-C isqrt](https://github.com/yuvadm/tiva-c/blob/master/utils/isqrt.c), [Sensor Fusion](https://github.com/ser94mor/sensor-fusion)
- `compound-interest`: [GitHub topic](https://github.com/topics/compound-interest-calculator)
- `population`: [cubic population model](https://link.springer.com/article/10.1186/s13662-021-03399-5)
- `collision-detect`: [cplusplus forum](https://cplusplus.com/forum/general/262632/)
- `adc-calibration`: quadratic calibration curve for sensor readings
- `volume-threshold`: cubic volume check in manufacturing software
- `motor-torque`: torque quadratic in angular velocity
- `polynomial-check`: checksum polynomial threshold
