// Source: Formal Verification of Safety I&C System Designs (Nuclear Power Plant)
//   https://www.researchgate.net/publication/251206498
//
// Domain: nuclear reactor coolant control — safety-critical I&C
//
// Real CTL property from nuclear safety verification:
//   "Low water level always eventually leads to coolant inflow"
//   AG(lowLevel == 1 → AF(coolantOk == 1))
//   T2 syntax: [AG](lowLevel != 1 || [AF](coolantOk == 1))
//
// NLA: heat generation is quadratic in power level (power*power)
//   Invariant: power*power + power - 2*heat == 0
//   Loop condition power*power + power - 2*heat + c < k  reduces to  c < k
//
// Program structure:
//   Phase 1 — reactor ramp-up: NLA loop with quadratic heat accumulation
//     Inner branch: coolant regulation tracks thermal safety state
//   Phase 2 — shutdown monitoring: nondeterministic thermal events

extern int __VERIFIER_nondet_int(void);

//CTL [AG](lowLevel != 1 || [AF](coolantOk == 1))

int main() {
    int power, coolant, heat, c, k;
    k = __VERIFIER_nondet_int();
    power = 0;
    coolant = 0;
    heat = 0;
    c = 0;

    int lowLevel, coolantOk;
    lowLevel = 0;
    coolantOk = 0;

    // Phase 1: reactor ramp-up (NLA loop)
    // Heat accumulates quadratically with power level
    while (1) {
        if (!(power*power + power - 2*heat + c < k))
            break;

        c = c + 1;
        heat = heat + power;
        power = power + 1;

        // Coolant regulation: if heat exceeds coolant capacity
        if (heat > coolant) {
            coolant = coolant + 1;
            lowLevel = 1;   // coolant insufficient — low level alarm
            coolantOk = 0;
        } else {
            lowLevel = 0;
            coolantOk = 1;  // coolant adequate — safe
        }
    }

    // Phase 2: shutdown monitoring — nondeterministic thermal events
    // Models: coolant pump cycling, residual heat transients
    while (1) {
        int nd = __VERIFIER_nondet_int();
        if (nd > 0) {
            coolantOk = 1;  // coolant restored
            lowLevel = 0;
        } else {
            coolantOk = 1;  // coolant still adequate during shutdown
            lowLevel = 0;
        }
    }

    return 0;
}
