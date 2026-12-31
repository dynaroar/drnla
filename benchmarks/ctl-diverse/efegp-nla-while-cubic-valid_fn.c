// extern int __VERIFIER_nondet_int(void);

//CTL EF{EG{p==0}}

// ARGS: -domain polyhedra

int main() {
    int y;
    y = ?;
    int nd;

    int p;
    p = 0;

    while (y*y*y <= 64 && y*y >= 1) {
        y++;
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = 0;
        else
            p = 0;
    }
    return 0;
}
