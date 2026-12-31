// Source: https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9983851/ (checksum polynomial evaluation)
extern int __VERIFIER_nondet_int(void);
//CTL ([EF](p==0)) && ([EF](p==1))
// Checksum: polynomial evaluation threshold (quartic)
// x^4 > 256 → |x| > 4 → x >= 5 || x <= -5
// LIA: symmetric disjunction from even power
int main() {
    int x, y;
    x = __VERIFIER_nondet_int();
    y = __VERIFIER_nondet_int();
    int p = 2;
    while (y > 0) {
        if (x*x*x*x > 256) y = y - 3;
        y--;
        p = 1;
    }
    p = 0;
    return 0;
}
