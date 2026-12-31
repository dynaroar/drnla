// extern int __VERIFIER_nondet_int(void);

//CTL OR{AG{p>0}}{EF{p==0}}

// ARGS: -domain polyhedra

int main() {
    int x, y;
    x = ?;
    y = ?;
    int nd;

    int p;
    p = 2;

    while (y > 0) {
        if ((x >= 9) || (x <= -7)) y = y - 2;
        y--;
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = -1;
        else
            p = 3;
    }
    return 0;
}
