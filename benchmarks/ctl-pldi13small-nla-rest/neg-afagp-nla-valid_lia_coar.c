#include "../ctl.h"

// ************************************************************
// EXPECTED RANKING:    x' < x  /\  x > 0
//
// But should fail because AG(p) cannot be established.
// ************************************************************

int x, y, z, c, k, n, p, start;
unsigned int pc;
int __phi() { return CEG( CEF( CAP(p <= 0) ) ); }
int __rho_1_;
int __rho_2_;

void init() { p = 0; start = 0; }

int body() {
    start = 1;
    start = 0;
    a = nondet();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = nondet();

   
    while (1) {
        if (c > k) break;
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;
    }

    while(1) {
        __rho_2_ = nondet();
        if (__rho_2_ > 0)
            p = 1;
        else 
            p = 0;
    }
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

