// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

// ARGS: -domain polyhedra

int main() {
    int y;
    y = ?;
    int nd;

    int p;
    p = 0;

    while (y <= 4 && (y >= 1 || y <= -1)) {
        y++;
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
