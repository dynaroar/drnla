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
// With integer constants: v*v + 4*v > 21
// Factors as (v+7)(v-3) > 0.
//
// safetyBudget tracks a risk budget (risk-budget model):
//   recovers +1 per cycle, depleted -4 on each safety violation.
//   When exhausted (<=0), system enters safe shutdown.
//
// NLA: v*v + 4*v > 21
// LIA: v >= 4 || v <= -8  (asymmetric from reaction time shift)
//
// CTL: "Whenever unsafe braking is detected, safe shutdown is reachable"
//   AG(varUnsafe == 1 -> EF(varSafe == 1))
//   T2: [AG](varUnsafe != 1 || [EF](varSafe == 1))

extern int __VERIFIER_nondet_int(void);

//CTL [AG](varUnsafe != 1 || [EF](varSafe == 1))

int main() {
    int v, safetyBudget;
    v = __VERIFIER_nondet_int();
    safetyBudget = __VERIFIER_nondet_int();

    int varUnsafe, varSafe;
    varUnsafe = 0;
    varSafe = 0;

    while (safetyBudget > 0) {
        safetyBudget = safetyBudget + 1;

        if (v*v + 4*v > 21) {
            safetyBudget = safetyBudget - 4;
            varUnsafe = 1;
            varSafe = 0;
        } else {
            varUnsafe = 0;
            varSafe = 1;
        }
    }

    varSafe = 1;
    varUnsafe = 0;
    return 0;
}
