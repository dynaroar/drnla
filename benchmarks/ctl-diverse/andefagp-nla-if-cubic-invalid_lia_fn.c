// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

// ARGS: -domain polyhedra

int main() {
    int x;
    x = ?;
    int nd;

    int p;
    p = 0;

    if (x <= 2 && x >= 2) {
    } else {
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = -1;
        else
            p = 2;
    }
    return 0;
}
