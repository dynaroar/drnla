// extern int __VERIFIER_nondet_int(void);

//CTL AF{p>0}

// ARGS: -precondition "err == 0 && err <= k - 2" -domain polyhedra

int main() {
    int k, err, err_sq;
    k = ?;
    err = 0;
    err_sq = 0;
    int nd;
    int p;
    p = 0;

    while (err <= k - 2) {
        err_sq = err_sq + err;
        err = err + 1;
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
