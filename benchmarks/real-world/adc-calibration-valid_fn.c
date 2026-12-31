// extern int __VERIFIER_nondet_int(void);

//CTL EF{p==0}

// ARGS: -domain polyhedra

int main() {
    int v, y;
    v = ?;
    y = ?;
    int p;
    p = 2;

    while (y > 0) {
        if (v*v - 10*v > 24) {
            y = y - 3;
        }
        y = y - 1;
        p = 1;
    }

    p = 0;
    return 0;
}
