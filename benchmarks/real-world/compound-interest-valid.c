// Source: https://github.com/topics/compound-interest-calculator
// Source: https://www.geeksforgeeks.org/c/c-program-for-compound-interest/
extern int __VERIFIER_nondet_int(void);
//CTL [AF](p>0)
// Compound interest: balance accumulates period payments
// Invariant: n*n - 2*balance - n == 0
// Guard: n*n - 2*balance < k  =>  n < k
int main() {
    int k, n, balance;
    k = __VERIFIER_nondet_int();
    n = 0; balance = 0;
    int p; p = 0;
    while (n*n - 2*balance < k) {
        balance = balance + n;
        n = n + 1;
    }
    p = 1;
    return 0;
}
