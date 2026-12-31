// extern int __VERIFIER_nondet_int(void);

//CTL AF{p>0}

// ARGS: -precondition "t == 0 && t <= k" -domain polyhedra

int main() {
    int k, t, h;
    k = ?;
    t = 0;
    h = 0;
    int nd;
    int p;
    p = 0;

    while (t*t - 2*h <= k) {
        h = h + t;
        t = t + 1;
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
