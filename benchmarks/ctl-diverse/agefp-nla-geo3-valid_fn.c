// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -precondition "c == 1 && c < k" -domain polyhedra

int main() {
    int z, a, k;
    int x, y, c;
    z = ?;
    a = ?;
    k = ?;
    x = a;
    y = 1;
    c = 1;

    int p;
    p = 1;

    while (z*x - x + a - a*z*y + c < k) {
        c = c + 1;
        x = x * z + a;
        y = y * z;
        p = 1;
    }
    p = 1;
    return 0;
}
