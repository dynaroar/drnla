// extern int __VERIFIER_nondet_int(void);

//CTL AND{EF{p==1}}{AG{p>=0}}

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
    int nd;

    int p;
    p = 0;

    while (z*x - x + a - a*z*y + c < k) {
        c = c + 1;
        x = x * z + a;
        y = y * z;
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
