extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int x, y;
    x = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();

    int p;
    p = 0;

    while (y > 0) {
        if ((x >= 9) || (x <= -7)) y = y - 2;
        y--;
        p = 0;
    }
    p = 0;
    return 0;
}
