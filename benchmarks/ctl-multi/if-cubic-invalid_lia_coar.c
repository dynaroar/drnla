
int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    p = 2;
    x = nondet();
}

int body() {
    if (x<=2 && x>=2){
         p = 1;
        return 1;
    } else {
        p = x - 2;
        return 0;
    }

}

