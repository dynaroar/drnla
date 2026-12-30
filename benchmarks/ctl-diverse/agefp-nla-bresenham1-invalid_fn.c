// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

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

    int p;
    p = 0;

    while (2*Y*x - 2*X*y - X + 2*Y - v + c <= k) {
        if (v < 0) {
            v = v + 2 * Y;
        } else {
            v = v + 2 * (Y - X);
            y++;
        }
        x++;
        c++;
        p = 0;
    }
    p = 0;
    return 0;
}
