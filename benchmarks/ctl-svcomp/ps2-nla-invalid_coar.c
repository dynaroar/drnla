int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {

    k = nondet();

    y = 0;
    x = 0;
    c = 0;

    p = 2;
}

//CTL ([EF](p==0)) && ([EF](p==1))


int body() {
    
    while (1) {
        // __VERIFIER_assert((y * y) - 2 * x + y == 0);

        if (!(c + (y * y) - 2 * x + y < k))
            break;

        c = c + 1;
        y = y + 1;
        x = y + x;
        p = 1;
    }
    // __VERIFIER_assert((y*y) - 2*x + y == 0);

    p = c+k;
    return 0;
}





