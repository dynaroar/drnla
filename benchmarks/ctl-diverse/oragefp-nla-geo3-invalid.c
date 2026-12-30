extern int __VERIFIER_nondet_int(void);

//CTL ([AG](p>0)) || ([EF](p==0))

int main() {
    int z, a, k;
    int x, y, c;
    z = __VERIFIER_nondet_int();
    a = __VERIFIER_nondet_int();
    k = __VERIFIER_nondet_int();
    x = a;
    y = 1;
    c = 1;
    int nd;

    int p;
    p = 2;

    while (z*x - x + a - a*z*y + c < k) {
        c = c + 1;
        x = x * z + a;
        y = y * z;
    }

    while(1) {
        nd = __VERIFIER_nondet_int();
        if (nd > 0)
            p = -1;
        else
            p = 3;
    }
    return 0;
}
