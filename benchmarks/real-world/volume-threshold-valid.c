// Real-world NLA example: cubic volume threshold check (CAD / 3D-printing)
extern int __VERIFIER_nondet_int(void);
//CTL ([EF](p==0)) && ([EF](p==1))
// CAD/3D printing: volume exceeds threshold
// x*x*x > 64 → ddr found (p-x <= -3) && (-p-x <= -6)
int main() {
    int x, y;
    x = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();
    int p = 2;
    while (y > 0) {
        if (x*x*x > 64) y = y - 4;
        y--;
        p = 1;
    }
    p = 0;
    return 0;
}
