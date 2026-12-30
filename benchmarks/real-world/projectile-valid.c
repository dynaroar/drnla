// Source: https://pages.mtu.edu/~shene/COURSES/cs201/NOTES/chap02/projectile.html
extern int __VERIFIER_nondet_int(void);
//CTL [AF](p>0)
// Projectile: h accumulates velocity increments
// Invariant: t*t - 2*h - t == 0
// Guard: t*t - 2*h <= k  =>  t <= k
int main() {
    int k, t, h;
    k = __VERIFIER_nondet_int();
    t = 0; h = 0;
    int p; p = 0;
    while (t*t - 2*h <= k) {
        h = h + t;
        t = t + 1;
    }
    p = 1;
    return 0;
}
