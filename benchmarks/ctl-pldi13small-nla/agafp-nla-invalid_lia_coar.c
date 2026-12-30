#include "../ctl.h"

// ************************************************************
// EXPECTED RANKING:    y' < y  /\  y > 0
// ************************************************************

int xp,x, y, a, z, n, c, k, p;
unsigned int pc;
int __phi() { return CAG( CAF( CAP(p > 0) ) ); }
int __rho_1_;
int __rho_2_;

void init() { p = 0;}

int body() {
    a = nondet();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = nondet();

    if(xp>0) {
        while (1) { p = p + 1; }
    }
    else {
        while (1) {
            if (c > k) break;
            n = n + 1;
            x = x + y;
            y = y + z;
            z = z + 6;
            c = c + 1;
        }
        p = 0;
    }
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

