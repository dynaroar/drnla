#include "../ctl.h"

// ************************************************************
// EXPECTED RANKING:    x' < x  /\  x > 0
// ************************************************************

int x, y, z, c, k, n, p, nd;
unsigned int pc;
int __phi() { return CEG( CEF( CAP(p <= 0) ) ); }

void init() { p = 0; }

int body() {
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
        nd = nondet();
        if (nd > 0)
            p = 1;
        else 
            p = 2;
    }
    while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

