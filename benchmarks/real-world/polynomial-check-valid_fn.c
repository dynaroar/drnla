// extern int __VERIFIER_nondet_int(void);

//CTL EF{p==0}

// ARGS: -domain polyhedra

int main() {
    int x, y;
    x = ?;
    y = ?;
    int p;
    p = 2;

    while (y > 0) {
        if (x*x*x*x > 256) {
            y = y - 3;
        }
        y = y - 1;
        p = 1;
    }

    p = 0;
    return 0;
}
