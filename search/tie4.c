// Exact search for ties of minimal-surface integral boxes in dimension 4.
// Written by Claude (Opus 5.5) for the 4D follow-up to Smith's integral-box-uniqueness repo;
// the segmented-sieve layout follows Smith's search/tie3_seg.c.
//
// For a 4-box a<=b<=c<=d of volume n, half-surface e3 = n/a + n/b + ab(c+d).
// Every minimal box is reached from its two smallest edges (a,b), with a^4<=n, b>=a,
// a*b^3<=n, and then (c,d) is the 2D optimum of m=n/(ab) (restriction lemma; the 2D optimum is
// unique: c = largest divisor of m with c<=sqrt(m)). Other (a,b) give valid boxes too, so the
// minimum over this enumeration is the true minimum and every minimal box appears in it.
//
// Modes:
//   tie4 one n                print all minimal boxes of n
//   tie4 mult W E0 E1         check n = e*W for e in [E0,E1)
//   tie4 range N0 N1          exhaustive check of every n in [N0,N1) (segmented sieve)
//   tie4 smooth X W B3 [X0]   check every n in [X0,X] not excluded by the skip rule of the note
//                             (the 'skip rule' corollary), enumerating floor(X^(1/4))-smooth n by depth-first search.
//                             B3: W is the only 3D tie N < B3 (Smith's search: B3 = 1e10).
//                             (The code enumerates floor(X^(1/4))+1-smooth n, a harmless superset.)
//
// Build: gcc -O3 -march=native -fopenmp -o tie4 tie4.c -lm
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
#define BLOCK 65536
#define MAXD 40000
#define MAXT 16

static uint32_t *primes; static int nprimes;
static void sieve_small(uint32_t lim) {
    uint8_t *c = calloc(lim + 1, 1); primes = malloc(sizeof(uint32_t) * (lim / 2 + 10)); nprimes = 0;
    for (uint32_t i = 2; i <= lim; i++) {
        if (c[i]) continue;
        primes[nprimes++] = i;
        for (uint64_t j = (uint64_t)i * i; j <= lim; j += i) c[j] = 1;
    }
    free(c);
}
static inline uint64_t isqrt64(uint64_t m) {
    uint64_t r = (uint64_t)sqrtl((long double)m);
    while (r * r > m) r--;
    while ((r + 1) * (r + 1) <= m) r++;
    return r;
}
static inline uint64_t iroot(uint64_t n, int k) {   // floor(n^(1/k)) for k=3,4
    uint64_t r = (uint64_t)powl((long double)n, 1.0L / k);
    for (;;) { u128 p = 1; for (int i = 0; i < k; i++) p *= r; if (p > n) r--; else break; }
    for (;;) { u128 p = 1; for (int i = 0; i < k; i++) p *= (r + 1); if (p <= n) r++; else break; }
    return r;
}
static int cmpu64(const void *x, const void *y) {
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y; return a < b ? -1 : a > b;
}
typedef struct { uint64_t p; uint8_t e; } PF;

static int gen_divs(const PF *f, int nf, uint64_t *divs) {
    int nd = 1; divs[0] = 1;
    for (int i = 0; i < nf; i++) {
        int base = nd; uint64_t pk = 1;
        for (int e = 1; e <= f[i].e; e++) {
            pk *= f[i].p;
            for (int j = 0; j < base; j++) divs[nd++] = divs[j] * pk;
        }
    }
    qsort(divs, nd, sizeof(uint64_t), cmpu64);
    return nd;
}
// largest index with divs[idx] <= x
static inline int upto(const uint64_t *d, int nd, uint64_t x) {
    int lo = 0, hi = nd - 1;
    while (lo < hi) { int mid = (lo + hi + 1) / 2; if (d[mid] <= x) lo = mid; else hi = mid - 1; }
    return lo;
}
// returns number of distinct minimal sorted boxes (capped at MAXT), fills best and tuples
static int min4(uint64_t n, const uint64_t *divs, int nd, u128 *bestout, uint64_t T[][4]) {
    uint64_t r4 = iroot(n, 4);
    u128 best = ~(u128)0; int nt = 0;
    int ia_max = upto(divs, nd, r4);
    const long double SLACK = 1.0L + 1e-12L;   // pruning is only done with a safety margin
    long double nn = (long double)n, n23 = cbrtl(nn * nn);
    // a descending from n^(1/4): lower bound n/a + 3 a^(1/3) n^(2/3) (AM-GM on b,c,d) increases as
    // a decreases (a <= n^(1/4)), so we can stop once it exceeds the best value found.
    for (int ia = ia_max; ia >= 0; ia--) {
        uint64_t a = divs[ia], na = n / a;
        if (best != ~(u128)0 && (nn / a + 3.0L * cbrtl((long double)a) * n23) > (long double)best * SLACK) break;
        uint64_t r3 = iroot(na, 3);
        int ib_max = upto(divs, nd, r3);
        long double sa = sqrtl((long double)a * nn);
        // b descending from (n/a)^(1/3): lower bound n/a + n/b + 2 sqrt(a b n) increases as b decreases
        for (int ib = ib_max; ib >= ia; ib--) {
            uint64_t b = divs[ib];
            if (best != ~(u128)0 && ((long double)na + nn / b + 2.0L * sa * sqrtl((long double)b)) > (long double)best * SLACK) break;
            if (na % b) continue;
            uint64_t m = na / b, s = isqrt64(m);
            int ic = upto(divs, nd, s);
            while (m % divs[ic]) ic--;
            uint64_t c = divs[ic], d = m / c;
            u128 v = (u128)na + n / b + (u128)a * b * (c + d);
            if (v > best) continue;
            uint64_t t[4] = {a, b, c, d}, tmp;   // sort
            for (int i = 1; i < 4; i++) for (int j = i; j > 0 && t[j - 1] > t[j]; j--) { tmp = t[j]; t[j] = t[j - 1]; t[j - 1] = tmp; }
            if (v < best) { best = v; nt = 0; }
            int dup = 0;
            for (int q = 0; q < nt; q++) if (!memcmp(T[q], t, sizeof t)) dup = 1;
            if (!dup && nt < MAXT) { memcpy(T[nt], t, sizeof t); nt++; }
        }
    }
    *bestout = best;
    return nt;
}
static void factor(uint64_t n, PF *f, int *nf) {
    *nf = 0;
    for (uint64_t p = 2; p * p <= n; p += (p == 2 ? 1 : 2)) {
        if (n % p) continue;
        uint8_t e = 0; while (n % p == 0) { n /= p; e++; }
        f[*nf].p = p; f[*nf].e = e; (*nf)++;
    }
    if (n > 1) { f[*nf].p = n; f[*nf].e = 1; (*nf)++; }
}
static void print_res(uint64_t n, u128 best, int nt, uint64_t T[][4]) {
    printf("n=%llu half_surface=%llu minimisers=%d:", (unsigned long long)n, (unsigned long long)best, nt);
    for (int q = 0; q < nt; q++)
        printf(" (%llu,%llu,%llu,%llu)", (unsigned long long)T[q][0], (unsigned long long)T[q][1],
               (unsigned long long)T[q][2], (unsigned long long)T[q][3]);
    printf("\n");
}

// ---------- smooth mode: n <= X that survive the pruning lemmas (paper/note.tex, skip rule) ----------
// Skip n if it is a prime power, or if (W does not divide n) and there is a prime P | n with
// n/P < B3 and either P^4 > n, or (P || n and P^5 >= n). B3 = bound below which the only 3D tie is W.
static uint64_t SX, SW, SB3, SX0 = 0;
static long s_visit, s_comp, s_ties;
#pragma omp threadprivate(s_visit, s_comp, s_ties)
static uint64_t *sdivs;
#pragma omp threadprivate(sdivs)

static void visit(uint64_t n, PF *f, int nf) {
    s_visit++;
    if (nf < 2 || n < 16 || n < SX0) return;
    if (n % SW) {
        for (int i = 0; i < nf; i++) {
            uint64_t P = f[i].p;
            if (n / P >= SB3) continue;
            u128 P4 = (u128)P * P * P * P;
            if (P4 > n) return;
            if (f[i].e == 1 && P4 * P >= n) return;
        }
    }
    s_comp++;
    int nd = gen_divs(f, nf, sdivs);
    uint64_t T[MAXT][4]; u128 best; int nt = min4(n, sdivs, nd, &best, T);
    if (nt > 1) {
        s_ties++;
        #pragma omp critical
        { print_res(n, best, nt, T); fflush(stdout); }
    }
}
// extend n (factorisation f[0..nf), primes in decreasing order) by primes with index < k
static void dfs(uint64_t n, PF *f, int nf, int k) {
    for (int t = 0; t < k; t++) {
        uint64_t p = primes[t];
        if ((u128)n * p > SX) break;
        uint64_t m = n; uint8_t e = 0;
        while ((u128)m * p <= SX) {
            m *= p; e++;
            f[nf].p = p; f[nf].e = e;
            visit(m, f, nf + 1);
            dfs(m, f, nf + 1, t);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: see source\n"); return 1; }
    if (!strcmp(argv[1], "smooth")) {   // tie4 smooth X W B3 [X0]: n in [X0, X]
        SX = strtoull(argv[2], 0, 10); SW = strtoull(argv[3], 0, 10); SB3 = strtoull(argv[4], 0, 10);
        if (argc > 5) SX0 = strtoull(argv[5], 0, 10);
        uint64_t pm = iroot(SX, 4) + 1;
        sieve_small((uint32_t)pm);
        // prefixes: (largest prime power) x (second largest prime power or nothing)
        typedef struct { uint64_t n; PF f[2]; int nf, k; } Pre;
        int cap = 1 << 22, np = 0; Pre *pre = malloc(sizeof(Pre) * cap);
        for (int i = 0; i < nprimes; i++) {
            uint64_t p = primes[i], n1 = 1; uint8_t e1 = 0;
            while ((u128)n1 * p <= SX) {
                n1 *= p; e1++;
                pre[np].n = n1; pre[np].f[0].p = p; pre[np].f[0].e = e1; pre[np].nf = 1; pre[np].k = 0; np++;
                for (int j = 0; j < i; j++) {
                    uint64_t q = primes[j], n2 = n1; uint8_t e2 = 0;
                    if ((u128)n2 * q > SX) break;
                    while ((u128)n2 * q <= SX) {
                        n2 *= q; e2++;
                        pre[np].n = n2; pre[np].f[0].p = p; pre[np].f[0].e = e1;
                        pre[np].f[1].p = q; pre[np].f[1].e = e2; pre[np].nf = 2; pre[np].k = j; np++;
                        if (np >= cap) { fprintf(stderr, "prefix overflow\n"); return 1; }
                    }
                }
            }
        }
        fprintf(stderr, "primes<=%llu: %d, prefixes: %d\n", (unsigned long long)pm, nprimes, np);
        long V = 0, C = 0, Tt = 0;
        #pragma omp parallel reduction(+:V, C, Tt)
        {
            s_visit = s_comp = s_ties = 0;
            sdivs = malloc(sizeof(uint64_t) * 200000);
            PF f[64];
            #pragma omp for schedule(dynamic, 1)
            for (int t = 0; t < np; t++) {
                f[0] = pre[t].f[0]; f[1] = pre[t].f[1];
                visit(pre[t].n, f, pre[t].nf);
                if (pre[t].nf == 2) dfs(pre[t].n, f, 2, pre[t].k);
            }
            V = s_visit; C = s_comp; Tt = s_ties;
        }
        printf("smooth X0=%llu X=%llu: visited %ld smooth n, computed %ld, ties %ld\n",
               (unsigned long long)SX0, (unsigned long long)SX, V, C, Tt);
        return 0;
    }
    if (!strcmp(argv[1], "one") || !strcmp(argv[1], "mult")) {
        uint64_t W = strtoull(argv[2], 0, 10), e0 = 1, e1 = 2;
        if (!strcmp(argv[1], "mult")) { e0 = strtoull(argv[3], 0, 10); e1 = strtoull(argv[4], 0, 10); }
        #pragma omp parallel for schedule(dynamic, 1)
        for (uint64_t e = e0; e < e1; e++) {
            uint64_t n = W * e; PF f[64]; int nf; factor(n, f, &nf);
            uint64_t *divs = malloc(sizeof(uint64_t) * 200000);
            int nd = gen_divs(f, nf, divs);
            uint64_t T[MAXT][4]; u128 best; int nt = min4(n, divs, nd, &best, T);
            if (nt > 1 || !strcmp(argv[1], "one")) {
                #pragma omp critical
                { printf("e=%llu ", (unsigned long long)e); print_res(n, best, nt, T); fflush(stdout); }
            }
            free(divs);
        }
        return 0;
    }
    // range mode
    uint64_t N0 = strtoull(argv[2], 0, 10), N1 = strtoull(argv[3], 0, 10);
    if (N0 < 16) N0 = 16;
    sieve_small((uint32_t)isqrt64(N1) + 1);
    long ties = 0, checked = 0;
    uint64_t nblocks = (N1 - N0 + BLOCK - 1) / BLOCK;
    #pragma omp parallel reduction(+:ties, checked)
    {
        uint64_t *rem = malloc(sizeof(uint64_t) * BLOCK);
        PF (*fac)[16] = malloc(sizeof(PF[16]) * BLOCK);
        uint8_t *nf = malloc(BLOCK);
        uint64_t *divs = malloc(sizeof(uint64_t) * MAXD);
        #pragma omp for schedule(dynamic, 1)
        for (uint64_t blk = 0; blk < nblocks; blk++) {
            uint64_t lo = N0 + blk * BLOCK, hi = lo + BLOCK; if (hi > N1) hi = N1;
            uint64_t len = hi - lo;
            for (uint64_t i = 0; i < len; i++) { rem[i] = lo + i; nf[i] = 0; }
            for (int t = 0; t < nprimes; t++) {
                uint64_t p = primes[t];
                if (p * p >= hi) break;
                uint64_t start = (lo + p - 1) / p * p;
                for (uint64_t x = start; x < hi; x += p) {
                    uint64_t i = x - lo; uint8_t e = 0;
                    while (rem[i] % p == 0) { rem[i] /= p; e++; }
                    fac[i][nf[i]].p = p; fac[i][nf[i]].e = e; nf[i]++;
                }
            }
            for (uint64_t i = 0; i < len; i++) {
                uint64_t n = lo + i;
                if (rem[i] > 1) { fac[i][nf[i]].p = rem[i]; fac[i][nf[i]].e = 1; nf[i]++; }
                if (nf[i] < 2) { checked++; continue; }   // prime powers: unique (paper/note.tex)
                int nd = gen_divs(fac[i], nf[i], divs);
                uint64_t T[MAXT][4]; u128 best; int nt = min4(n, divs, nd, &best, T);
                checked++;
                if (nt > 1) {
                    ties++;
                    #pragma omp critical
                    { print_res(n, best, nt, T); fflush(stdout); }
                }
            }
        }
    }
    printf("checked %ld values of n in [%llu, %llu): ties %ld\n", checked,
           (unsigned long long)N0, (unsigned long long)N1, ties);
    return 0;
}
