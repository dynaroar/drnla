// extern int __VERIFIER_nondet_int(void);

//CTL AF{p>0}

// ARGS: -precondition "n == 0 && n < k" -domain polyhedra

int main() {
    int k, n, balance;
    k = ?;
    n = 0;
    balance = 0;
    int nd;
    int p;
    p = 0;

    while (n*n - 2*balance < k) {
        balance = balance + n;
        n = n + 1;
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = 1;
        else
            p = 2;
    }
    return 0;
}
