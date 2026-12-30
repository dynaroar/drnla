/* program computing a divisor for factorisation, by Knuth 4.5.4 Alg C ? */
/*
extern void __VERIFIER_error() __attribute__((__noreturn__));
extern double __VERIFIER_nondet_double(void);
extern void __VERIFIER_assume(int expression);
void __VERIFIER_assert(int cond) {
    if (!(cond)) {
    ERROR:
        __VERIFIER_error();
    }
    return;
}
*/
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init(){
    A = nondet();
    R = nondet();

    u = 2 * R + 1;
    v = 1;
    r = R * R - A;
    p = 2;

    cc = 0;
    kk = nondet();
    c = 0;
    k = nondet();

}

int body() {
    //__VERIFIER_assume((R - 1) * (R - 1) < A);
    if ((R - 1) * (R - 1) >= A) return 0;
    //__VERIFIER_assume(A <= R * R);
    //__VERIFIER_assume(A % 2 == 1);
    if (A % 2 != 1) return 0;

    while (1) {
        if (u*u - v*v - 2*u + 2*v - 4*(A+r) + cc >= kk) break;
      //__VERIFIER_assert(4*(A+r) == u*u - v*v - 2*u + 2*v);
      //if (!(r != 0)) break;

        while (1) {
            if (u*u - v*v - 2*u + 2*v - 4*(A+r) + c > k) break;
          //__VERIFIER_assert(4*(A+r) == u*u - v*v - 2*u + 2*v);
          //if (!(r > 0)) break;
            r = r - v;
            v = v + 2;
            c++;
        }

        p = 1;
        while (1) {
            if (4*(A+r) - u*u - v*v - 2*u + 2*v + c > k) break;
          //__VERIFIER_assert(4*(A+r) == u*u - v*v - 2*u + 2*v);
          //if (!(r < 0))    break;
            r = r + u;
            u = u + 2;
            c++;
        }
        p = c-k;
     }

    /* p = c-k; */
    //__VERIFIER_assert(4*A == u*u - v*v  - 2*u + 2*v);
    return 0;
}
