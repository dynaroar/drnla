// Source: PolyBench/C jacobi-2d.c — 2-D Jacobi stencil computation
//   https://www.cs.colostate.edu/~pouchet/software/polybench/
//
// Domain: scientific computing / PDE stencil kernels
//
// Abstracted Jacobi sweep with NLA work accumulation.
// NLA invariant: z*z - 12*y - 6*z + 12 == 0 (Cohen's cubic identity)
// Loop guard: z*z - 12*y - 6*z + 12 + c <= k  reduces to  c <= k
//
// CTL (T2 syntax, using named variables):
//   [AG](varSweep != 1 || [AF](varDone == 1))
//   "Whenever a sweep starts, convergence is always eventually reached"
//
// This is a request-response liveness property:
//   varSweep==1 is the "request" (sweep started)
//   varDone==1 is the "response" (sweep completed)

extern int __VERIFIER_nondet_int(void);

int main() {
    int k, n, x, y, z, c;
    k = __VERIFIER_nondet_int();
    n = 0; x = 0; y = 1; z = 6; c = 0;

    int varSweep, varDone;
    varSweep = 0;
    varDone = 0;

    // Sweep started
    varSweep = 1;

    // NLA loop: cubic work accumulation
    // Invariant: z*z - 12*y - 6*z + 12 == 0
    while (1) {
        if (!((z*z) - 12*y - 6*z + 12 + c <= k))
            break;

        c = c + 1;
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
    }

    // Sweep completed — convergence reached
    varDone = 1;
    varSweep = 0;

    return 0;
}
