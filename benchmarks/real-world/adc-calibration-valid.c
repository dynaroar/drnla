// Source: https://www.circuitbread.com/tutorials/embedded-c-programming-with-the-pic18f14k50-14-distance-meter-using-hc-sr04-ultrasonic-sensor
extern int __VERIFIER_nondet_int(void);
//CTL ([EF](p==0)) && ([EF](p==1))
// Embedded: ADC sensor range validation
// Quadratic calibration: v*v - 10*v - 24 > 0 → (v-12)(v+2) > 0
// LIA: v >= 13 || v <= -3 (asymmetric disjunction)
int main() {
    int v, y;
    v = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();
    int p = 2;
    while (y > 0) {
        if (v*v - 10*v > 24) y = y - 3;
        y--;
        p = 1;
    }
    p = 0;
    return 0;
}
