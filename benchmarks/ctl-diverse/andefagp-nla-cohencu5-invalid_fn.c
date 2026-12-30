// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

// ARGS: -precondition "c == 0 && c <= k" -domain polyhedra

int main() {
    int a, n, x, y, z;
    int c, k;
    a = ?;
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = ?;
    int nd;

    int p;
    p = 0;

    while ((z*z) - 12*y - 6*z + 12 + c <= k) {
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;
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
