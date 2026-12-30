int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
   y = nondet();
   p = 2;
}

int body() {
    while(1){
        if(!(y <= 4 && (y>=1 || y<=-1))) break;
         y++;
         p = 1;
    }
    p = y - 1;
    return 0;
}
