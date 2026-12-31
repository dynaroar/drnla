// extern int __VERIFIER_nondet_int(void);

//CTL AG{OR{varUnsafe!=1}{EF{varSafe==1}}}

// ARGS: -domain polyhedra

int main() {
    int v, safetyBudget;
    int varUnsafe, varSafe;
    int a;

    v = ?;
    safetyBudget = ?;

    while (safetyBudget > 0) {
        a = ?;
        v = v + a;

        if (v >= 3 || v <= -7) {
            safetyBudget = safetyBudget - 4;
            varUnsafe = 1;
            varSafe = 0;
        } else {
            if (safetyBudget < 20)
                safetyBudget = safetyBudget + 1;
            varUnsafe = 0;
            varSafe = 1;
        }
    }
    return 0;
}
