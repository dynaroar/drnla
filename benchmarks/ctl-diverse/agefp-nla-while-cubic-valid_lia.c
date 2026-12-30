extern int __VERIFIER_nondet_int(void);

//CTL [AG]([EF](p==1))

int main() {
    int y;
    y = __VERIFIER_nondet_int();

    int p;
    p = 1;

    while (y <= 4 && (y >= 1 || y <= -1)) {
        y++;
        p = 1;
    }
    p = 1;
    return 0;
}
