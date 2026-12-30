// extern int __VERIFIER_nondet_int(void);

//CTL AF{p>0}

// ARGS: -precondition "x == 0 && v == 0 && 3*x <= k" -domain polyhedra

int main() {
    int k, x, v, dist;
    k = ?;
    x = 0;
    v = 0;
    dist = 0;
    int nd;
    int p;
    p = 0;

    while (x*v - 2*dist <= k) {
        dist = dist + v;
        x = x + 1;
        v = v + 3;
    }

    while(1) {
        nd = ?;
        if (nd > 0)
            p = 1;
        else
            p = 2;
    }
    return 0;
}
