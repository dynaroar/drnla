/* 
   Geometric Series
computes x = sum(z^k)[k=0..k-1], y = z^(k-1)
*/

//CTL ([EF](p==0)) && ([EF](p==1))

int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {

    z = nondet();
    a = nondet();
    k = nondet();

    x = a;
    y = 1;
    c = 1;

    p = 2;
}

int body() {
    while (1) {
        // __VERIFIER_assert(z*x - x + a - a*z*y == 0);

        if (!(z*x - x + a - a*z*y + c < k))
            break;

        c = c + 1;
        x = x * z + a;
        y = y * z;

        p = c + k;
    }

    p = 0;
    // __VERIFIER_assert(z*x - x + a - a*z*y == 0);
    /* return x; */
    return 0;
}
