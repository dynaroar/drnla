extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int k, y, x, c;
    k = __VERIFIER_nondet_int();
    y = 0;
    x = 0;
    c = 0;

    int p;
    p = 1;

    while (c + -2*y*y*y*y*y*y - 6*y*y*y*y*y - 5*y*y*y*y + y*y + 12*x < k) {
        c = c + 1;
        y = y + 1;
        x = y * y * y * y * y + x;
        p = 1;
    }
    p = 1;
    return 0;
}
