
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    x = nondet();
    y = nondet();
    p = 2;
 }

int body() {
    while (1){
        if (y<=0) break;
        if((x > 7) || (x< -7)) y = y - 5;
        y-- ;
        p = 1;
    }
    p = y - 1;
    /* return x; */
    return 0;
 }
