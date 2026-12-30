int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    k = nondet();

    y = 0;
    x = 0;
    c = 0;

    p = 2;

}

int body() {
    while (1) {
        // __VERIFIER_assert(6*x - 2*y*y*y - 3*y*y - y == 0);

        if (!(c + 6*x - 2*y*y*y - 3*y*y - y < k))
            break;

        c = c + 1;
        y = y + 1;
        x = y * y + x;
        p = 1;
   
    }
    // __VERIFIER_assert(6*x - 2*y*y*y - 3*y*y - y == 0);
    p = c + k;
    return 0;
}
