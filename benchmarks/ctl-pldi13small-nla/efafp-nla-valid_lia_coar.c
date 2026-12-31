#include "../ctl.h"

// ************************************************************
// EXPECTED CHUTE:      __rho_1_ > 0
// RANKING:             x' < x     y' < y
// ************************************************************

int xp, a, x, y, z, n, k, c, p;
unsigned int pc;
int __phi() { return CEF( CAF( CAP(p > 0) ) ); }
int __rho_1_;
int __rho_2_;

void init() { p = 0; xp = 5; }

int body() {
    a = nondet();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = nondet();

    while(1) {
        if ( xp < 0 ) break; 
        __rho_1_ = nondet();
        if (__rho_1_ > 0) {
            xp = xp - 1;
        } else {
            p = 0;
        }
    }

    while (1) {
        if (c > k) break;
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;
    }
  
    p = 1;
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

