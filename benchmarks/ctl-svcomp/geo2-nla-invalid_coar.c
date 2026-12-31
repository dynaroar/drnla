/* 
   Geometric Series
   computes x = sum(z^k)[k=0..k-1], y = z^(k-1)
*/
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    z = nondet();
    k = nondet();

    x = 1;
    y = 1;
    c = 0;

    p = 2;
}

int body() {

    while (1) {
        // __VERIFIER_assert(1 + x*z - x - z*y == 0);

        if (!(1 + x*z - x - z*y + c < k))
            break;

        c = c + 1;
        x = x * z + 1;
        y = y * z;

        p = c -k;
    }

    p = 0;
    // __VERIFIER_assert(1 + x*z - x - z*y == 0);
    return 0;
}

