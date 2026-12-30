/* extended Euclid's algorithm */
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    a = b = xp = q = r = s = 0;
    x = nondet();
    y = nondet();
    p = 2;

}

int body() {
     if (x>=1 && y>=1) {
        a = x;
        b = y;
        xp = 1;
        q = 0;
        r = 0;
        s = 1;
   
        while (1) {
            if (!(y * r + x * xp != x * q + y * s)) break;
            //__VERIFIER_assert(1 == p * s - r * q);
            //__VERIFIER_assert(a == y * r + x * p);
            //__VERIFIER_assert(b == x * q + y * s);

            if (a > b) {
                a = a - b;
                xp = xp - q;
                r = r - s;
            } else {
                b = b - a;
                q = q - p;
                s = s - r;
            }

            p = 1;
        }
    
    	//__VERIFIER_assert(a - b == 0);    
    	//__VERIFIER_assert(p*x + r*y - b == 0);
    	//__VERIFIER_assert(q*r - p*s + 1 == 0);
    	//__VERIFIER_assert(q*x + s*y - b == 0);
        p = (a-b+1);
    }
    return 0;
}
