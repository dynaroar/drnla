/* shift_add algorithm for computing the 
   product of two natural numbers
*/
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
 
    a = nondet();
    b = nondet();
    x = a;
    y = b;
    z = 0;

    p = 2;

}

int body() {
    // assume_abort_if_not(b >= 1);

    if (b < 1) {
        return 0;
    }

    while (1) {
        // __VERIFIER_assert(z + x * y == a * b);
        if (!(y + z + x * y - a * b != 0))
            break;

        if (y % 2 == 1) {
            z = z + x;
            y = y - 1;
        }
        x = 2 * x;
        y = y / 2;
        p = 1;
    }
    // __VERIFIER_assert(z == a * b);

    p = y + 1;
    return 0;
}
