/* extended Euclid's algorithm */
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    x = nondet();
    y = nondet();
    //assume_abort_if_not(x >= 1);
    //assume_abort_if_not(y >= 1);

    a = x;
    b = y;
    xp = 1;
    q = 0;
    r = 0;
    s = 1;
    p = 2;
    temp = 0;

    c = k = 0;
    d = v = 0;
}

int body() {
    while (1) {
        if (!(b != 0))
            break;
        c = a;
        k = 0;

        while (1) {
            if (!(c >= b))
                break;
            d = 1;
            v = b;

            while (1) {
                //__VERIFIER_assert(a == y * r + x * p);
                //__VERIFIER_assert(b == x * q + y * s);
                //__VERIFIER_assert(a == k * b + c);
                //__VERIFIER_assert(v == b * d);

                if (!(c >= 2 * b * d))
                    break;
                d = 2 * d;
                v = 2 * v;
            }
            c = c - v;
            k = k + d;
        }

        p = 1;

        a = b;
        b = c;
        /* int temp; */
        temp = xp;
        xp = q;
        q = temp - q * k;
        temp = r;
        r = s;
        s = temp - s * k;
    }

    p = b - c + 1;
    //__VERIFIER_assert(p*x - q*x + r*y - s*y  == a);
    return 0;
}
