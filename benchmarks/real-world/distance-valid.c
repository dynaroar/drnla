// Source: https://github.com/commaai/openpilot
// Source: https://rosettacode.org/wiki/Distance_and_Bearing
extern int __VERIFIER_nondet_int(void);
//CTL [AF](p>0)
// Distance: dist accumulates with increasing velocity
// Invariant: x*v - 2*dist - 3*x == 0
// Guard: x*v - 2*dist <= k  =>  ddr found v <= k
int main() {
    int k, x, v, dist;
    k = __VERIFIER_nondet_int();
    x = 0; v = 0; dist = 0;
    int p; p = 0;
    while (x*v - 2*dist <= k) {
        dist = dist + v;
        x = x + 1;
        v = v + 3;
    }
    p = 1;
    return 0;
}
