extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int a, n, x, y, z;
    int c, k;
    a = __VERIFIER_nondet_int();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = __VERIFIER_nondet_int();

    int p;
    p = 1;

    while (c <= k) {
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;
        p = 1;
    }
    p = 1;
    return 0;
}
