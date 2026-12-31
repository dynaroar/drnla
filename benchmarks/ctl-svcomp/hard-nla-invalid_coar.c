/*
  hardware integer division program, by Manna
  returns q==A//B
  */

int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    A = nondet();
    B = nondet();
    //assume_abort_if_not(B >= 1);

    r = A;
    d = B;
    xp = 1;
    q = 0;
    p = 2;
}

int body() {
    if (B < 1) return 0;
    while (1) {
        // __VERIFIER_assert(q == 0);
        // __VERIFIER_assert(r == A);
        // __VERIFIER_assert(d == B * p);
        if (!(r >= B * xp)) break;

        d = 2 * d;
        xp = 2 * xp;
    }
    p = 1;
    while (1) {
        // __VERIFIER_assert(A == q*B + r);
        // __VERIFIER_assert(d == B*p);

        if (!(A - q*B - r + xp != 1)) break;

        d = d / 2;
        xp = xp / 2;
        if (r >= d) {
            r = r - d;
            q = q + xp;
        }
    }
    p = xp;
    // __VERIFIER_assert(A == d*q + r);
    // __VERIFIER_assert(B == d);    
    return 0;
}
