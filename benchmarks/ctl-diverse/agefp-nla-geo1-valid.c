extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int z, k;
    int x, y, c;
    z = __VERIFIER_nondet_int();
    k = __VERIFIER_nondet_int();
    x = 1;
    y = z;
    c = 1;

    int p;
    p = 1;

    while (x*z - x - y + 1 + c < k) {
        c = c + 1;
        x = x * z + 1;
        y = y * z;
        p = 1;
    }
    p = 1;
    return 0;
}
