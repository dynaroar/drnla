extern int __VERIFIER_nondet_int(void);

//CTL ([EF](p==1)) && ([AG](p>=0))

int main() {
    int X, Y;
    int v, x, y;
    int c, k;
    X = __VERIFIER_nondet_int();
    Y = __VERIFIER_nondet_int();
    v = 2 * Y - X;
    y = 0;
    x = 0;
    c = 0;
    k = __VERIFIER_nondet_int();
    int nd;

    int p;
    p = 0;

    while (2*Y*x - 2*X*y - X + 2*Y - v + c <= k) {
        if (v < 0) {
            v = v + 2 * Y;
        } else {
            v = v + 2 * (Y - X);
            y++;
        }
        x++;
        c++;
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
