#include "../ctl.h"

// ************************************************************
// EXPECTED CHUTE:      __rho_1_ > 0
//
// EXPECTED RANKING:    x' < x  /\  x > 0
// ************************************************************

int x, y, z, c, k, n, p, start;
unsigned int pc;
int __phi() { return CEG( CAF( CAP(p <= 0) ) ); }
int __rho_1_;
int __rho_2_;

void init() { p = 0; x = 5; }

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
    }
  p = 1;
  while(1) {
    __rho_1_ = nondet();
    if (__rho_1_ > 0) {
      p = 0;
    }
  }
  while(1) { if(dummy>0) break; } L_return: return 0;
}

int main() {}

