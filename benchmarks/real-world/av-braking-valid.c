// Source: Autonomous vehicle braking — discrete kinematics
//   https://www.ncbi.nlm.nih.gov/pmc/articles/PMC11679464/
//   (Advanced Trajectory Planning and Control for Autonomous Vehicles)
//
// Domain: autonomous driving / safety-critical control
//
// Discrete kinematics: v = v + a (acceleration), s = s + v (position)
// With constant acceleration a=2:
//   After n steps: v = 2n, s = sum(2i, i=1..n) = n*(n+1)
//   NLA invariant: v*v + 2*v - 4*s == 0
//
// Loop guard: v*v + 2*v - 4*s + c < k  reduces to  c < k
//
// CTL (T2 syntax, using named variables):
//   [AG](varBraking != 1 || [AF](varStopped == 1))
//   "Whenever braking is engaged, the vehicle always eventually stops"
//   This is the core safety liveness property for AV emergency braking.

extern int __VERIFIER_nondet_int(void);

//CTL [AG](varBraking != 1 || [AF](varStopped == 1))

int main() {
    int k, v, s, c;
    k = __VERIFIER_nondet_int();
    v = 0;
    s = 0;
    c = 0;

    int varBraking, varStopped;
    varBraking = 0;
    varStopped = 0;

    // Braking engaged
    varBraking = 1;

    // Discrete kinematics: quadratic position growth
    // Invariant: v*v + 2*v - 4*s == 0
    while (1) {
        if (!(v*v + 2*v - 4*s + c < k))
            break;

        c = c + 1;
        v = v + 2;
        s = s + v;
    }

    // Vehicle stopped
    varStopped = 1;
    varBraking = 0;

    return 0;
}
