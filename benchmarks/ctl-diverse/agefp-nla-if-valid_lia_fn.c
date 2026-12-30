// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -domain polyhedra

int main() {
    int x;
    x = ?;

    int p;
    p = 1;

    if ((x <= 6 && x >= 6) || (x <= -6 && x >= -6)) {
        p = 1;
    } else {
        p = 1;
    }
    p = 1;
    return 0;
}
