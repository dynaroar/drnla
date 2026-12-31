#include "../ctl.h"

int x, y, c, k, p;
unsigned int pc;
int __phi() { return CEG( CAP(p <= 0) ); }

void init() { p = 0;  }

int body() {
    k = nondet();
    y = 0;
    x = 0;
    c = 0;
     
    while (1) {
        if (c + 6*x - 2*y*y*y - 3*y*y - y >= k) break;
        c = c + 1;
        y = y + 1;
        x = y * y + x;
    }
    p = 1;
 while(1) { if(dummy>0) break; } L_return: return 0;  
}

int main() {}

