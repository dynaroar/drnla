extern int __VERIFIER_nondet_int(void);

//CTL ([AG](p>0)) || ([EF](p==0))

int main() {
    int y;
    y = __VERIFIER_nondet_int();
    int nd;

    int p;
    p = 2;

    while (y <= 4 && (y >= 1 || y <= -1)) {
        y++;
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
