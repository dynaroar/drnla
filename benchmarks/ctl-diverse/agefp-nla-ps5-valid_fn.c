// extern int __VERIFIER_nondet_int(void);

//CTL AG{EF{p==1}}

// ARGS: -precondition "c == 0 && c < k" -domain polyhedra

int main() {
    int k, y, x, c;
    k = ?;
    y = 0;
    x = 0;
    c = 0;

    int p;
    p = 1;

    while (c + 6*y*y*y*y*y + 15*y*y*y*y + 10*y*y*y - 30*x - y < k) {
        c = c + 1;
        y = y + 1;
        x = y * y * y * y + x;
        p = 1;
    }
    p = 1;
    return 0;
}
