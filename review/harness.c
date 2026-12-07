#define main tie4_main
#include "tie4.c"
#undef main
int main(void) {
    unsigned long long n; static uint64_t divs[200000];
    while (scanf("%llu", &n) == 1) {
        PF f[64]; int nf; factor(n, f, &nf);
        int nd = gen_divs(f, nf, divs);
        uint64_t T[MAXT][4]; u128 best; int nt = min4(n, divs, nd, &best, T);
        // print sorted boxes in canonical order
        for (int i = 0; i < nt; i++) for (int j = i+1; j < nt; j++) if (memcmp(T[j], T[i], 32) < 0) { uint64_t t[4]; memcpy(t,T[i],32); memcpy(T[i],T[j],32); memcpy(T[j],t,32);} 
        printf("%llu S=%llu nmin=%d", n, (unsigned long long)best, nt);
        for (int i = 0; i < nt; i++) printf(" (%lu,%lu,%lu,%lu)", T[i][0], T[i][1], T[i][2], T[i][3]);
        printf("\n");
    }
}
