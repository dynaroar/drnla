#include "../ctl.h"

// ************************************************************
// EXPECTED RANKING:    x' < x  /\  x > 0
// ************************************************************

int x, p, nd, y, k, c;
unsigned int pc;
int __phi() { return CAF( CAG( CAP(p > 0) ) ); }

void init() { p = 0; }

int body() {

    k = nondet();

    y = 0;
    x = 0;
    c = 0;

    while (1) {
        /* if (!(c + (y * y) - 2 * x + y < k)) */
          if (!(c < k))
               break;

        c = c + 1;
        y = y + 1;
        x = y + x;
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

