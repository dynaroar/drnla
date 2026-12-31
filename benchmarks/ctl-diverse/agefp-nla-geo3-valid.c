extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int z, a, k;
    int x, y, c;
    z = __VERIFIER_nondet_int();
    a = __VERIFIER_nondet_int();
    k = __VERIFIER_nondet_int();
    x = a;
    y = 1;
    c = 1;

    int p;
    p = 1;

    while (z*x - x + a - a*z*y + c < k) {
        c = c + 1;
        x = x * z + a;
        y = y * z;
        p = 1;
    }
    p = 1;
    return 0;
}
