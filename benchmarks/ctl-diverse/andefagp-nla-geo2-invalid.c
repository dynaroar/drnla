extern int __VERIFIER_nondet_int(void);

//CTL ([EF](p==1)) && ([AG](p>=0))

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
    p = 0;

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
            p = 2;
    }
    return 0;
}
