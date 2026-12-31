// extern int __VERIFIER_nondet_int(void);

//CTL OR{AG{p>0}}{EF{p==0}}

// ARGS: -precondition "c == 0 && c < k" -domain polyhedra

int main() {
    int k, y, x, c;
    k = ?;
    y = 0;
    x = 0;
    c = 0;
    int nd;

    int p;
    p = 2;

    while (c + -2*y*y*y*y*y*y - 6*y*y*y*y*y - 5*y*y*y*y + y*y + 12*x < k) {
        c = c + 1;
        y = y + 1;
        x = y * y * y * y * y + x;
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
