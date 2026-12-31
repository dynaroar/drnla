// extern int __VERIFIER_nondet_int(void);

//CTL OR{AG{p>0}}{EF{p==0}}

// ARGS: -precondition "c == 0 && c <= k" -domain polyhedra

int main() {
    int X, Y;
    int v, x, y;
    int c, k;
    X = ?;
    Y = ?;
    v = 2 * Y - X;
    y = 0;
    x = 0;
    c = 0;
    k = ?;
    int nd;

    int p;
    p = 2;

    while (2*Y*x - 2*X*y - X + 2*Y - v + c <= k) {
        if (v < 0) {
            v = v + 2 * Y;
        } else {
            v = v + 2 * (Y - X);
            y++;
        }
        x++;
        c++;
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
