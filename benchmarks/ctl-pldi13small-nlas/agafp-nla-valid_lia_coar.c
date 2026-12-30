#include "../ctl.h"

// ************************************************************
// EXPECTED RANKING:    y' < y  /\  y > 0
// ************************************************************

int xp,x, y, z, c, k, n, p;
unsigned int pc;
int __phi() { return CAG( CAF( CAP(p > 0) )); }
int __rho_1_;
int __rho_2_;

void init() { p = 0; }

int body() {
    k = nondet();

    y = 0;
    x = 0;
    c = 0;
    p = 0;
    xp = nondet();

    if(xp>0) {
        p = p + 1;
    }
    else {
        while (1) {
            while (1) {
                if (c >= k) break;
                c = c + 1;
                y = y + 1;
                x = y * y * y + x;
            }
            p = 1;
        }
        while(1) { if(dummy>0) break; } L_return: return 0;
    }

}

int main() {}

