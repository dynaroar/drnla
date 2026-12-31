// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

// ARGS: -precondition "c == 0 && c < k" -domain polyhedra

int main() {
    int k, y, x, c;
    k = ?;
    y = 0;
    x = 0;
    c = 0;
    int nd;

    int p;
    p = 0;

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
            p = 2;
    }
    return 0;
}
