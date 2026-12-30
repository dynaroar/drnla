// extern int __VERIFIER_nondet_int(void);

//CTL AF{p>0}

// ARGS: -precondition "pop == 0 && pop <= k" -domain polyhedra

int main() {
    int k, pop, growth;
    k = ?;
    pop = 0;
    growth = 0;
    int nd;
    int p;
    p = 0;

    while (pop*pop - 2*growth <= k) {
        growth = growth + pop;
        pop = pop + 1;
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
