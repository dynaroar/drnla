// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -domain polyhedra

int main() {
    int x, y;
    x = ?;
    y = ?;

    int p;
    p = 1;

    while (y > 0) {
        if ((x >= 9) || (x <= -7)) y = y - 2;
        y--;
        p = 1;
    }
    p = 1;
    return 0;
}
