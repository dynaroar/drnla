#include "../ctl.h"

// ************************************************************
// EXPECTED CHUTE:      __rho_1_ > 0
//
// EXPECTED RANKING:    x' < x      y' < y
// ************************************************************

int x, p, y, n, a, s, t, k, c;
unsigned int pc;
int __phi() { return CAF( CEF( CAP(p > 0) ) ); }
int __rho_1_;

void init() { p = 0; x = 5; y = 5; }

int body() {
    /* while(1) { */
    /*   if(y < 0) break; */
    /*   y = y - 1;  */
    /* } */

    n = nondet();
    k = nondet();

    a = 0;
    s = 1;
    t = 1;
    c = 0;
     
    /* while (t*t - 4*s + 2*t + 1 + c <= k) { */
    while (1) {
        /* if (t*t - 4*s + 2*t + 1 + c > k) break; */
        if (c > k) break;
        a = a + 1;
        t = t + 2;
        s = s + t;
        c = c + 1;
    }

    
    while(1) {
        if(x < 0) break; 
        __rho_1_ = nondet();
        if (__rho_1_ > 0) {
            x = x - 1;
        }
    }
    p = 1;
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

