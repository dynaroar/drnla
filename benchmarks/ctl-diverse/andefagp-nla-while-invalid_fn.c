// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

// ARGS: -domain polyhedra

int main() {
    int x, y;
    x = ?;
    y = ?;
    int nd;

    int p;
    p = 0;

    while (y > 0) {
        if (x*x - 2*x >= 63) y = y - 2;
        y--;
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
