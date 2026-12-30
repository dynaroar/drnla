// Source: https://www.researchgate.net/figure/PID-control-loop-and-robot-kinematics_fig1_249862533
extern int __VERIFIER_nondet_int(void);
//CTL ([EF](p==0)) && ([EF](p==1))
// Motor control: torque limit check (quadratic in speed)
// x*x - 2*x >= 63 → (x-1)^2 >= 64 → x >= 9 || x <= -7
// LIA: asymmetric disjunction from completing the square
int main() {
    int x, y;
    x = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();
    int p = 2;
    while (y > 0) {
        if (x*x - 2*x >= 63) y = y - 2;
        y--;
        p = 1;
    }
    p = 0;
    return 0;
}
