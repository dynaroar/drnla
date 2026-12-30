// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -domain polyhedra

int main() {
    int y;
    y = ?;

    int p;
    p = 0;

    while (y*y*y <= 64 && y*y >= 1) {
        y++;
        p = 0;
    }
    p = 0;
    return 0;
}
