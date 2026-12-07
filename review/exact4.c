// Independent referee program: exact minimal 4-boxes by FULL enumeration of all sorted
// 4-boxes a<=b<=c<=d of volume n (no 2D shortcut, no pruning, exact integer arithmetic).
//
// Modes:
//   exact4 range LO HI          all n in [LO,HI] (inclusive), segmented-sieve factorisation;
//                               prints every tie, and counts.
//   exact4 list                 read n (one per line) from stdin, trial-division factorisation;
//                               prints n, min half-surface, #minimal boxes, the boxes, #boxes total.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

#define MAXD 20000
#define MAXREC 64

typedef struct { u64 best; int nbest; u64 rec[MAXREC][4]; u64 nboxes; } res_t;

static int cmpu64(const void *x, const void *y) {
    u64 a = *(const u64 *)x, b = *(const u64 *)y; return a < b ? -1 : a > b;
}

// divisors from factorisation
static int gen_divs(const u64 *p, const int *e, int k, u64 *D) {
    int nd = 1; D[0] = 1;
    for (int i = 0; i < k; i++) {
        int cur = nd; u64 pw = 1;
        for (int j = 1; j <= e[i]; j++) {
            pw *= p[i];
            for (int t = 0; t < cur; t++) D[nd++] = D[t] * pw;
        }
    }
    qsort(D, nd, sizeof(u64), cmpu64);
    return nd;
}

static void solve(u64 n, const u64 *D, int nd, res_t *r) {
    r->best = UINT64_MAX; r->nbest = 0; r->nboxes = 0;
    for (int i = 0; i < nd; i++) {
        u64 a = D[i];
        if ((u128)a * a * a * a > n) break;
        u64 na = n / a;
        for (int j = i; j < nd; j++) {
            u64 b = D[j];
            if ((u128)a * b * b * b > n) break;
            if (na % b) continue;
            u64 m = na / b;
            for (int l = j; l < nd; l++) {
                u64 c = D[l];
                if ((u128)c * c > m) break;
                if (m % c) continue;
                u64 d = m / c;
                // half surface = bcd + acd + abd + abc
                u128 S = (u128)b * c * d + (u128)a * c * d + (u128)a * b * d + (u128)a * b * c;
                if (S >> 64) { fprintf(stderr, "overflow\n"); exit(1); }
                r->nboxes++;
                u64 s = (u64)S;
                if (s < r->best) { r->best = s; r->nbest = 0; }
                if (s == r->best) {
                    if (r->nbest < MAXREC) { r->rec[r->nbest][0]=a; r->rec[r->nbest][1]=b; r->rec[r->nbest][2]=c; r->rec[r->nbest][3]=d; }
                    r->nbest++;
                }
            }
        }
    }
}

static int factor_td(u64 n, u64 *p, int *e) {
    int k = 0;
    for (u64 q = 2; q * q <= n; q += (q == 2 ? 1 : 2)) {
        if (n % q == 0) { p[k] = q; e[k] = 0; while (n % q == 0) { n /= q; e[k]++; } k++; }
    }
    if (n > 1) { p[k] = n; e[k] = 1; k++; }
    return k;
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "list")) {
        static u64 D[MAXD]; res_t r; u64 n;
        while (scanf("%lu", &n) == 1) {
            u64 p[64]; int e[64]; int k = factor_td(n, p, e);
            int nd = gen_divs(p, e, k, D);
            solve(n, D, nd, &r);
            printf("%lu S=%lu nmin=%d nboxes=%lu", n, r.best, r.nbest, r.nboxes);
            for (int t = 0; t < r.nbest && t < MAXREC; t++)
                printf(" (%lu,%lu,%lu,%lu)", r.rec[t][0], r.rec[t][1], r.rec[t][2], r.rec[t][3]);
            printf("\n");
        }
        return 0;
    }
    if (argc >= 4 && !strcmp(argv[1], "range")) {
        u64 LO = strtoull(argv[2], 0, 10), HI = strtoull(argv[3], 0, 10);
        if (LO < 1) LO = 1;
        // primes up to sqrt(HI)
        u64 sq = 1; while ((sq + 1) * (sq + 1) <= HI) sq++;
        char *comp = calloc(sq + 2, 1); u64 *pr = malloc(sizeof(u64) * (sq + 2)); int np = 0;
        for (u64 i = 2; i <= sq; i++) if (!comp[i]) { pr[np++] = i; for (u64 j = i * i; j <= sq; j += i) comp[j] = 1; }
        const u64 BLK = 1 << 16;
        u64 nblk = (HI - LO) / BLK + 1;
        u64 total = 0, ties = 0, maxbox = 0;
        #pragma omp parallel reduction(+:total,ties) reduction(max:maxbox)
        {
            u64 *rem = malloc(sizeof(u64) * BLK);
            u64 (*fp)[16] = malloc(sizeof(u64) * 16 * BLK);
            int (*fe)[16] = malloc(sizeof(int) * 16 * BLK);
            int *nf = malloc(sizeof(int) * BLK);
            u64 *D = malloc(sizeof(u64) * MAXD);
            res_t r;
            #pragma omp for schedule(dynamic, 1)
            for (u64 bk = 0; bk < nblk; bk++) {
                u64 lo = LO + bk * BLK, hi = lo + BLK - 1; if (hi > HI) hi = HI;
                if (lo > HI) continue;
                u64 len = hi - lo + 1;
                for (u64 i = 0; i < len; i++) { rem[i] = lo + i; nf[i] = 0; }
                for (int t = 0; t < np; t++) {
                    u64 p = pr[t]; if (p * p > hi) break;
                    u64 st = ((lo + p - 1) / p) * p;
                    for (u64 x = st; x <= hi; x += p) {
                        u64 i = x - lo; int ex = 0;
                        while (rem[i] % p == 0) { rem[i] /= p; ex++; }
                        fp[i][nf[i]] = p; fe[i][nf[i]] = ex; nf[i]++;
                    }
                }
                for (u64 i = 0; i < len; i++) {
                    u64 n = lo + i;
                    if (rem[i] > 1) { fp[i][nf[i]] = rem[i]; fe[i][nf[i]] = 1; nf[i]++; }
                    // self check of factorisation
                    u64 prod = 1; for (int t = 0; t < nf[i]; t++) for (int z = 0; z < fe[i][t]; z++) prod *= fp[i][t];
                    if (prod != n) { fprintf(stderr, "factor error %lu\n", n); exit(1); }
                    int nd = gen_divs(fp[i], fe[i], nf[i], D);
                    solve(n, D, nd, &r);
                    total++;
                    if (r.nboxes > maxbox) maxbox = r.nboxes;
                    if (r.nbest >= 2) {
                        ties++;
                        #pragma omp critical
                        {
                            printf("TIE %lu S=%lu nmin=%d", n, r.best, r.nbest);
                            for (int t = 0; t < r.nbest && t < MAXREC; t++)
                                printf(" (%lu,%lu,%lu,%lu)", r.rec[t][0], r.rec[t][1], r.rec[t][2], r.rec[t][3]);
                            printf("\n"); fflush(stdout);
                        }
                    }
                }
            }
        }
        printf("range [%lu,%lu]: %lu n checked, %lu ties, max sorted boxes per n %lu\n", LO, HI, total, ties, maxbox);
        return 0;
    }
    fprintf(stderr, "usage\n"); return 1;
}
