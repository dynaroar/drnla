int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    p = 2;
    x = nondet();
}

int body() {

    if ((x<= 6 && x>=6) || (x<= -6 && x>=-6)) {
        p = 1;
       return 1;
   }
    else {
        p = x - 6;
        return 0;
    }

}

int main() {}
