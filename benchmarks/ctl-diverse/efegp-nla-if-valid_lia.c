extern int __VERIFIER_nondet_int(void);

//CTL [EF]([EG](p==0))

int main() {
    int x;
    x = __VERIFIER_nondet_int();
    int nd;

    int p;
    p = 0;

    if ((x <= 6 && x >= 6) || (x <= -6 && x >= -6)) {
    } else {
    }

    while(1) {
        nd = __VERIFIER_nondet_int();
        if (nd > 0)
            p = 0;
        else
            p = 0;
    }
    return 0;
}
