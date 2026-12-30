int __phi() { return CAND(CEF(CAP(p == 0)), CEF(CAP(p == 1))); }

void init() {
    p = 2;
    x = nondet();
}

int body() {

    if (x*x == 36) {
        p = 1;
       return 1;
   }
    else {
        p = 0;
        return 0;
    }

}

int main() {}
