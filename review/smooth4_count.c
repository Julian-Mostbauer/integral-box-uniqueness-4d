// Independent referee re-implementation of the "smooth" search, written without reading tie4.c.
// DFS over all B-smooth n <= X (B given), each visited once (factorisation built in increasing
// prime order). For each n in (X0, X]:
//   - skip if n is 1 or a prime power;
//   - skip if W does not divide n and there is a prime P | n with n/P <= B3 and
//       (P^4 > n  or  (v_P(n) == 1 and P^5 >= n));      [referee's own reading of Cor. skip]
//   - otherwise solve EXACTLY by full enumeration of all sorted 4-boxes (no pruning).
// Usage: smooth4 X B X0 [W B3]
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

static int cmpu64(const void *x, const void *y) { u64 a = *(const u64 *)x, b = *(const u64 *)y; return a < b ? -1 : a > b; }
static int gen_divs(const u64 *p, const int *e, int k, u64 *D) {
    int nd = 1; D[0] = 1;
    for (int i = 0; i < k; i++) { int cur = nd; u64 pw = 1;
        for (int j = 1; j <= e[i]; j++) { pw *= p[i]; for (int t = 0; t < cur; t++) D[nd++] = D[t] * pw; } }
    qsort(D, nd, sizeof(u64), cmpu64); return nd;
}
static void solve(u64 n, const u64 *D, int nd, res_t *r) {
    r->best = UINT64_MAX; r->nbest = 0; r->nboxes = 0;
    for (int i = 0; i < nd; i++) { u64 a = D[i]; if ((u128)a*a*a*a > n) break; u64 na = n / a;
        for (int j = i; j < nd; j++) { u64 b = D[j]; if ((u128)a*b*b*b > n) break; if (na % b) continue; u64 m = na / b;
            for (int l = j; l < nd; l++) { u64 c = D[l]; if ((u128)c*c > m) break; if (m % c) continue; u64 d = m / c;
                u128 S = (u128)b*c*d + (u128)a*c*d + (u128)a*b*d + (u128)a*b*c;
                if (S >> 64) { fprintf(stderr, "overflow\n"); exit(1); }
                r->nboxes++; u64 s = (u64)S;
                if (s < r->best) { r->best = s; r->nbest = 0; }
                if (s == r->best) { if (r->nbest < MAXREC) { r->rec[r->nbest][0]=a; r->rec[r->nbest][1]=b; r->rec[r->nbest][2]=c; r->rec[r->nbest][3]=d; } r->nbest++; }
            } } }
}

static int COUNT_ONLY = 1;
static u64 X, X0, Wv, B3; static int np; static u64 pr[200000];
static u64 cnt_vis[256], cnt_pp[256], cnt_skip[256], cnt_comp[256], cnt_tie[256], cnt_small[256];

static void visit(u64 n, const u64 *fp, const int *fe, int k, u64 *D) {
    int t = omp_get_thread_num();
    if (n <= X0) { cnt_small[t]++; return; }
    cnt_vis[t]++;
    if (k <= 1) { cnt_pp[t]++; return; }
    if (n % Wv != 0) {
        for (int i = 0; i < k; i++) {
            u64 P = fp[i];
            if (n / P > B3) continue;           // n/P exact since P | n
            u128 P4 = (u128)P*P*P*P;
            if (P4 > n) { cnt_skip[t]++; return; }
            if (fe[i] == 1 && P4 * P >= n) { cnt_skip[t]++; return; }
        }
    }
    cnt_comp[t]++;
    if (COUNT_ONLY) return;
    int nd = gen_divs(fp, fe, k, D);
    res_t r; solve(n, D, nd, &r);
    if (r.nbest >= 2) {
        cnt_tie[t]++;
        #pragma omp critical
        { printf("TIE %lu S=%lu nmin=%d", n, r.best, r.nbest);
          for (int q = 0; q < r.nbest && q < MAXREC; q++) printf(" (%lu,%lu,%lu,%lu)", r.rec[q][0], r.rec[q][1], r.rec[q][2], r.rec[q][3]);
          printf("\n"); fflush(stdout); }
    }
}

// node: n with prime factors of index < i, factor list fp/fe of length k
static void dfs(u64 n, int i, u64 *fp, int *fe, int k, int spawn) {
    u64 D[0]; (void)D;
    for (int j = i; j < np; j++) {
        u64 p = pr[j];
        if ((u128)n * p > X) break;
        u64 m = n; int e = 0;
        while ((u128)m * p <= X) {
            m *= p; e++;
            if (spawn && m < X / 100000) {
                u64 cfp[32]; int cfe[32]; memcpy(cfp, fp, sizeof(u64)*k); memcpy(cfe, fe, sizeof(int)*k);
                cfp[k] = p; cfe[k] = e; u64 mm = m; int jj = j;
                #pragma omp task firstprivate(cfp, cfe, mm, jj, k)
                {
                    static __thread u64 *Dv = 0; if (!Dv) Dv = malloc(sizeof(u64) * MAXD);
                    visit(mm, cfp, cfe, k + 1, Dv);
                    dfs(mm, jj + 1, cfp, cfe, k + 1, 1);
                }
            } else {
                static __thread u64 *Dv = 0; if (!Dv) Dv = malloc(sizeof(u64) * MAXD);
                fp[k] = p; fe[k] = e;
                visit(m, fp, fe, k + 1, Dv);
                dfs(m, j + 1, fp, fe, k + 1, 0);
            }
        }
    }
}

int main(int argc, char **argv) {
    X = strtoull(argv[1], 0, 10); u64 B = strtoull(argv[2], 0, 10); X0 = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    Wv = argc > 4 ? strtoull(argv[4], 0, 10) : 3232819590ULL; B3 = argc > 5 ? strtoull(argv[5], 0, 10) : 10000000000ULL;
    for (u64 q = 2; q <= B; q++) { int ok = 1; for (u64 d = 2; d * d <= q; d++) if (q % d == 0) { ok = 0; break; } if (ok) pr[np++] = q; }
    fprintf(stderr, "X=%lu B=%lu X0=%lu primes=%d (largest %lu)\n", X, B, X0, np, pr[np-1]);
    #pragma omp parallel
    #pragma omp single
    {
        u64 fp[32]; int fe[32];
        // n = 1 is visited too (it is a "prime power" with k=0)
        static __thread u64 *Dv = 0; if (!Dv) Dv = malloc(sizeof(u64) * MAXD);
        visit(1, fp, fe, 0, Dv);
        dfs(1, 0, fp, fe, 0, 1);
        #pragma omp taskwait
    }
    u64 v=0, pp=0, sk=0, co=0, ti=0, sm=0;
    for (int t = 0; t < 256; t++) { v += cnt_vis[t]; pp += cnt_pp[t]; sk += cnt_skip[t]; co += cnt_comp[t]; ti += cnt_tie[t]; sm += cnt_small[t]; }
    printf("X=%lu B=%lu X0=%lu: smooth n in (X0,X]: %lu (n<=X0: %lu); prime powers %lu, skipped by corollary %lu, computed exactly %lu, ties %lu\n",
           X, B, X0, v, sm, pp, sk, co, ti);
    return 0;
}
