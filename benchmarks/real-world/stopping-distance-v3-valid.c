// Source: https://korkortonline.se/en/theory/reaction-braking-stopping/
// Real-world NLA example: vehicle stopping-distance model
// Source: https://github.com/ChrysMan/Compliance-with-the-Road-Traffic-Code-in-an-Autonomous-Driving-Agent
//   stopping_distance = (speed/10)*(speed/10) + ((speed/10)*3)  — v^2 + c*v pattern
// Source: https://github.com/Tonglipeng/aet-emergency-reverse
//   aet_calc_stopping_distance: reaction_distance + braking_distance (speed*reaction_time + speed*speed/(2*decel))
//
// Domain: autonomous vehicle — stopping distance with risk budget
//
// Stopping distance = reaction distance + braking distance:
//   d = v * t_react + v^2 / (2 * mu * g)
// Unsafe when d > d_available:
//   v^2 + (2*mu*g*t_react)*v > 2*mu*g*d_available
// With integer constants: v*v + 4*v > 15
// Roots at v = -2 ± sqrt(19); integer: v >= 3 || v <= -7
//
// safetyBudget tracks a risk budget (risk-budget model):
//   recovers +1 per cycle, depleted -4 on each safety violation.
//   When exhausted (<=0), system enters safe shutdown.
//
// Velocity evolves via random perturbation a in [-2,1] (wind, road grade).
//
// NLA: v*v + 4*v > 15
// LIA: v >= 3 || v <= -7  (disjunctive — reaction time shift breaks symmetry)
//
// CTL: "Whenever unsafe braking is detected, safe shutdown is reachable"
//   AG(varUnsafe == 1 -> EF(varSafe == 1))
//   T2: [AG](varUnsafe != 1 || [EF](varSafe == 1))

#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);

//CTL [AG](varUnsafe != 1 || [EF](varSafe == 1))

int main() {
    int v, safetyBudget;
    int varUnsafe, varSafe;
    int a;

    v = __VERIFIER_nondet_int();
    safetyBudget = __VERIFIER_nondet_int();

    while (safetyBudget > 0) {
        a = rand()%4 - 2;
        v = v + a;

        if (v*v + 4*v > 15) {
            safetyBudget = safetyBudget - 4;
            varUnsafe = 1;
            varSafe = 0;
        } else {
            if (safetyBudget < 20)
                safetyBudget = safetyBudget + 1;
            varUnsafe = 0;
            varSafe = 1;
        }
    }
    return 0;
}
