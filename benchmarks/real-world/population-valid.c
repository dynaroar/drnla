// Source: https://link.springer.com/article/10.1186/s13662-021-03399-5
extern int __VERIFIER_nondet_int(void);
//CTL [AF](p>0)
// Population: growth accumulates population increments
// Invariant: pop*pop - 2*growth - pop == 0
// Guard: pop*pop - 2*growth <= k  =>  pop <= k
int main() {
    int k, pop, growth;
    k = __VERIFIER_nondet_int();
    pop = 0; growth = 0;
    int p; p = 0;
    while (pop*pop - 2*growth <= k) {
        growth = growth + pop;
        pop = pop + 1;
    }
    p = 1;
    return 0;
}
