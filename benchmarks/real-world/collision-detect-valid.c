// Source: https://cplusplus.com/forum/general/262632/
extern int __VERIFIER_nondet_int(void);
//CTL ([EF](p==0)) && ([EF](p==1))
// Robotics: collision detection using squared coordinate
// if (x*x > 49) coordinate exceeds boundary 7
int main() {
    int x, y;
    x = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();
    int p = 2;
    while (y > 0) {
        if (x*x > 49) y = y - 5;
        y--;
        p = 1;
    }
    p = 0;
    return 0;
}
