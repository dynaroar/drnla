// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -precondition "c == 0 && c < k" -domain polyhedra

int main() {
    int z, k;
    int x, y, c;
    z = ?;
    k = ?;
    x = 1;
    y = 1;
    c = 0;

    int p;
    p = 1;

    while (1 + x*z - x - z*y + c < k) {
        c = c + 1;
        x = x * z + 1;
        y = y * z;
        p = 1;
    }
    p = 1;
    return 0;
}
