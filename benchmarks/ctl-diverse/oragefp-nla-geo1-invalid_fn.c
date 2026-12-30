// extern int __VERIFIER_nondet_int(void);

//CTL OR{AG{p>0}}{EF{p==0}}

// ARGS: -precondition "c == 1 && c < k" -domain polyhedra

int main() {
    int z, k;
    int x, y, c;
    z = ?;
    k = ?;
    x = 1;
    y = z;
    c = 1;
    int nd;

    int p;
    p = 2;

    while (x*z - x - y + 1 + c < k) {
        c = c + 1;
        x = x * z + 1;
        y = y * z;
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = -1;
        else
            p = 3;
    }
    return 0;
}
