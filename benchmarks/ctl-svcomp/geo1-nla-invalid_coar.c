/* 
   Geometric Series
   computes x=(z-1)* sum(z^k)[k=0..k-1] , y = z^k
   returns 1+x-y == 0
*/
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    z = nondet();
    k = nondet();

    x = 1;
    y = z;
    c = 1;

    p = 2;

}

int body() {
    while (1) {
        //__VERIFIER_assert(x*z - x - y + 1 == 0);

        if (!(x*z - x - y + 1 + c < k)) 
            break;

        c = c + 1;
        x = x * z + 1;
        y = y * z;

        p = 1;

    }  //geo1

    p = c+k;
        x = x * (z - 1);

    //__VERIFIER_assert(1 + x - y == 0);
    return 0;
}
