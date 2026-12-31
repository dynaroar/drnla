#include "../ctl.h"

// ************************************************************
// EXPECTED CHUTE:      __rho_1_ > 0
//
// EXPECTED RANKING:    x' < x      y' < y
// ************************************************************

int xp, p, x, y, z, c, k, n;
unsigned int pc;
int __phi() { return CEG( CAG( CAP(p <= 0) ) ); }
int __rho_1_;

void init() { p = 0; xp = 5;}

int body() {
    a = nondet();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = nondet();

    p = 0;
    xp = 5;
    while (1) {
        if (c > k) break;
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;
    }

    while(1) {
        if(xp < 0) break; 
        __rho_1_ = nondet();
        if (__rho_1_ > 0) {
            xp = xp - 1;
        }
    }
    p = 1;
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

