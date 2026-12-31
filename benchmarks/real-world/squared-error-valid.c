// Source: https://rosettacode.org/wiki/Sum_of_squares
// Source: https://github.com/swedishembedded/control
extern int __VERIFIER_nondet_int(void);
//CTL [AF](p>0)
// Squared error: err_sq accumulates sum of 0+1+2+...
// Invariant: err*err + err - 2*err_sq - 2*err == 0
// Guard: err*err + err - 2*err_sq < k  =>  ddr found err <= k - 2
int main() {
    int k, err, err_sq;
    k = __VERIFIER_nondet_int();
    err = 0; err_sq = 0;
    int p; p = 0;
    while (err*err + err - 2*err_sq < k) {
        err_sq = err_sq + err;
        err = err + 1;
    }
    p = 1;
    return 0;
}
