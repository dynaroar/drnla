// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -domain polyhedra

int main() {
    int x, y;
    x = ?;
    y = ?;

    int p;
    p = 0;

    while (y > 0) {
        if (x*x - 2*x >= 63) y = y - 2;
        y--;
        p = 0;
    }
    p = 0;
    return 0;
}
