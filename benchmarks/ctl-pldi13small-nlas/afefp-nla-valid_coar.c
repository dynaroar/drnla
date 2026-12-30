#include "../ctl.h"

// ************************************************************
// EXPECTED CHUTE:      __rho_1_ > 0
//
// EXPECTED RANKING:    x' < x      y' < y
// ************************************************************

int xp, x, p, y, X, Y, k, v, c;
unsigned int pc;
int __phi() { return CAF( CEF( CAP(p > 0) ) ); }
int __rho_1_;

void init() { p = 0; x = 5; }

int body() {
    X = nondet();
    Y = nondet();
    k = nondet();

    v = 2 * Y - X;
    y = 0;
    xp = 0;
    c = 0;
    
       
    while (1) {
        if (2*Y*xp - 2*X*y - X + 2*Y - v + c > k) break;
 
        if (v < 0) {
            v = v + 2 * Y;
        } else {
            v = v + 2 * (Y - X);
            y++;
        }
        xp++;
        c++;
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

