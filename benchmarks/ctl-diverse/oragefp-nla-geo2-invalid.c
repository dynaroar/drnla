extern int __VERIFIER_nondet_int(void);

//CTL ([AG](p>0)) || ([EF](p==0))

int main() {
    int z, k;
    int x, y, c;
    z = __VERIFIER_nondet_int();
    k = __VERIFIER_nondet_int();
    x = 1;
    y = 1;
    c = 0;
    int nd;

    int p;
    p = 2;

    while (1 + x*z - x - z*y + c < k) {
        c = c + 1;
        x = x * z + 1;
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
