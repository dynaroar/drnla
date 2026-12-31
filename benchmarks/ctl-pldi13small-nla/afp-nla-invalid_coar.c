#include "../ctl.h"

int y, p, a, n, x, z, c, k;
unsigned int pc;
int __phi() { return CAF( CAP(p > 0) ); }

void init() { p = 0;  }

int body() {
    a = nondet();
    n = 0;
    x = 0;
    y = 1;
    z = 6;
    c = 0;
    k = nondet();
    
    while (1) {
        if ((z*z) - 12*y - 6*z + 12 + c > k) break;
        n = n + 1;
        x = x + y;
        y = y + z;
        z = z + 6;
        c = c + 1;

        p = 1;
 
    }
  p = -1;
  while(1) { if(dummy>0) break; } while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

