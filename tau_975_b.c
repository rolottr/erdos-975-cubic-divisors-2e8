/*
 * tau_975_b.c — Independent Implementation B for Erdos Problem #975:
 *   T(X) = sum_{1 <= n <= X} tau(n^3 + 2).
 *
 * Completely independent architecture from Implementation A:
 *  - Cubic roots of x^3 + 2 == 0 (mod p) found via Cantor-Zassenhaus polynomial
 *    splitting in F_p[x]/(x^3 + 2) (zero Adleman-Manders-Miller).
 *  - 128-bit modular multiplication via radix-2^32 limb splitting (ZERO Montgomery
 *    multiplication, ZERO 64-bit inverse, ZERO CIOS), exact for all m < 2^95.
 *  - Different sieve block size: 500,000 integers per block (half Impl A's 1,000,000),
 *    paired into 1,000,000-block summaries for direct bit-for-bit A/B comparison.
 *  - Independent deterministic byte sieve for primes p <= X_MAX.
 *  - Independent unconditional algebraic Pocklington primality proof for every
 *    cofactor c >= psi_13 = 3,317,044,064,679,887,385,961,981.
 *
 * Compile: gcc -O3 -march=native -std=gnu11 -Wall -Wextra -fopenmp tau_975_b.c -lm -o tau_975_b
 */

#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef unsigned __int128 u128;

static const u128 PSI_13 = (u128)3317044064679ULL * (u128)1000000000000ULL + (u128)887385961981ULL;
static const uint64_t MR13[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
static const uint64_t MR64[7]  = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % (u128)m);
}

static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}

static uint64_t invmod64(uint64_t a, uint64_t p) {
    return powmod64(a % p, p - 2ULL, p);
}

/* Radix-2^32 exact 128-bit mulmod (ZERO Montgomery, exact for all m < 2^95) */
static inline u128 mulmod128_r32(u128 a, u128 b, u128 m) {
    uint64_t b0 = (uint32_t)b;
    uint64_t b1 = (uint32_t)(b >> 32);
    uint64_t b2 = (uint64_t)(b >> 64);
    u128 r = (b2 ? ((a * b2) % m) : 0);
    r = ((r << 32) + a * b1) % m;
    r = ((r << 32) + a * b0) % m;
    return r;
}

static u128 powmod128_r32(u128 a, u128 e, u128 m) {
    u128 r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod128_r32(r, a, m);
        a = mulmod128_r32(a, a, m);
        e >>= 1;
    }
    return r;
}

static u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int mr128_r32(u128 n) {
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 13; i++) {
        uint64_t a = MR13[i];
        if ((u128)a >= n) continue;
        u128 x = powmod128_r32(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) {
            x = mulmod128_r32(x, x, n);
            if (x == n - 1) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    for (int i = 0; i < 13; i++) {
        uint64_t p = MR13[i];
        if (n == p) return 1;
        if (n % p == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 7; i++) {
        uint64_t a = MR64[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) {
            x = mulmod64(x, x, n);
            if (x == n - 1) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

static uint64_t rho64(uint64_t n) {
    if ((n & 1) == 0) return 2;
    for (uint64_t c = 3; c < 300; c += 2) {
        uint64_t x = 3, y = 3, d = 1;
        while (d == 1) {
            x = (mulmod64(x, x, n) + c) % n;
            y = (mulmod64(y, y, n) + c) % n;
            y = (mulmod64(y, y, n) + c) % n;
            d = gcd64((x > y) ? (x - y) : (y - x), n);
        }
        if (d != n) return d;
    }
    for (uint64_t f = 3; f * f <= n; f += 2) if (n % f == 0) return f;
    return n;
}

static void factor64(uint64_t n, uint64_t *pf, int *npf) {
    if (n <= 1) return;
    for (int i = 0; i < 13; i++) {
        uint64_t q = MR13[i];
        if (n % q == 0) {
            int dup = 0;
            for (int j = 0; j < *npf; j++) if (pf[j] == q) { dup = 1; break; }
            if (!dup) pf[(*npf)++] = q;
            while (n % q == 0) n /= q;
        }
    }
    uint64_t stk[64]; int top = 0;
    if (n > 1) stk[top++] = n;
    while (top > 0) {
        uint64_t x = stk[--top];
        if (x <= 1) continue;
        if (is_prime64(x)) {
            int dup = 0;
            for (int j = 0; j < *npf; j++) if (pf[j] == x) { dup = 1; break; }
            if (!dup) pf[(*npf)++] = x;
        } else {
            uint64_t d = rho64(x);
            stk[top++] = d; stk[top++] = x / d;
        }
    }
}

static int pocklington_b(u128 c, uint64_t n) {
    uint64_t pf[64]; int npf = 0;
    u128 full = (u128)n * n * n + 2;
    if (c == full) {
        factor64(n + 1ULL, pf, &npf);
        factor64(n * n - n + 1ULL, pf, &npf);
    } else if (c * 2 == full) {
        pf[npf++] = 2;
        factor64(n >> 1, pf, &npf);
    } else return 0;

    u128 rem = c - 1;
    for (int i = 0; i < npf; i++) while (rem % pf[i] == 0) rem /= pf[i];
    if (rem != 1) return 0;

    for (int i = 0; i < npf; i++) {
        uint64_t q = pf[i];
        u128 exp_q = (c - 1) / q;
        int ok = 0;
        for (uint64_t a = 2; a < 200; a++) {
            u128 xq = powmod128_r32(a, exp_q, c);
            if (powmod128_r32(xq, q, c) != 1) return 0;
            if (xq != 1 && gcd128(xq - 1, c) == 1) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

static int is_square128(u128 x) {
    u128 r = (u128)sqrt((double)x);
    if (r == 0) r = 1;
    for (int i = 0; i < 6; i++) {
        u128 nr = (r + x / r) >> 1;
        if (nr == r || nr == r + 1) break;
        r = nr;
    }
    while (r * r > x) r--;
    while ((r + 1) * (r + 1) <= x) r++;
    return r * r == x;
}

/* Cantor-Zassenhaus root finding for x^3 + 2 == 0 (mod p) via F_p[x]/(x^3 + 2) */
typedef struct { uint64_t c0, c1, c2; } Poly3;

static inline Poly3 poly3_mul(Poly3 a, Poly3 b, uint64_t p) {
    /* x^3 == -2 (mod p) */
    uint64_t d0 = mulmod64(a.c0, b.c0, p);
    uint64_t d1 = (mulmod64(a.c0, b.c1, p) + mulmod64(a.c1, b.c0, p)) % p;
    uint64_t d2 = (mulmod64(a.c0, b.c2, p) + mulmod64(a.c1, b.c1, p) + mulmod64(a.c2, b.c0, p)) % p;
    uint64_t d3 = (mulmod64(a.c1, b.c2, p) + mulmod64(a.c2, b.c1, p)) % p;
    uint64_t d4 = mulmod64(a.c2, b.c2, p);
    uint64_t m2 = p - 2ULL;
    Poly3 r;
    r.c0 = (d0 + mulmod64(d3, m2, p)) % p;
    r.c1 = (d1 + mulmod64(d4, m2, p)) % p;
    r.c2 = d2;
    return r;
}

static Poly3 poly3_pow(Poly3 base, uint64_t e, uint64_t p) {
    Poly3 r = {1, 0, 0};
    while (e) {
        if (e & 1) r = poly3_mul(r, base, p);
        base = poly3_mul(base, base, p);
        e >>= 1;
    }
    return r;
}

/* Polynomial gcd in F_p[x] for deg <= 3 */
static int poly_gcd(uint64_t *a, int da, uint64_t *b, int db, uint64_t p) {
    while (da >= 0 && a[da] == 0) da--;
    while (db >= 0 && b[db] == 0) db--;
    while (db >= 0) {
        uint64_t inv = invmod64(b[db], p);
        while (da >= db) {
            uint64_t coef = mulmod64(a[da], inv, p);
            int shift = da - db;
            for (int i = 0; i <= db; i++) {
                uint64_t sub = mulmod64(coef, b[i], p);
                a[shift + i] = (a[shift + i] >= sub) ? (a[shift + i] - sub) : (a[shift + i] + p - sub);
            }
            while (da >= 0 && a[da] == 0) da--;
        }
        uint64_t tmp[4]; int dt = da;
        memcpy(tmp, a, sizeof(tmp)); memcpy(a, b, sizeof(tmp)); memcpy(b, tmp, sizeof(tmp));
        da = db; db = dt;
    }
    if (da >= 0) {
        uint64_t inv = invmod64(a[da], p);
        for (int i = 0; i <= da; i++) a[i] = mulmod64(a[i], inv, p);
    }
    return da;
}

static int cz_cubic_roots_neg2(uint32_t p, uint32_t roots[3]) {
    if (p == 2) { roots[0] = 0; return 1; }
    if (p == 3) { roots[0] = 1; return 1; }
    uint64_t neg2 = p - 2ULL;
    if (p % 3 == 2) {
        roots[0] = (uint32_t)powmod64(neg2, (2ULL * p - 1ULL) / 3ULL, p);
        return 1;
    }
    uint64_t e1 = (p - 1ULL) / 3ULL;
    if (powmod64(neg2, e1, p) != 1ULL) return 0;

    /* Split x^3 + 2 over F_p via gcd((x + a)^{(p-1)/3} - 1, x^3 + 2) */
    uint64_t r1 = 0;
    int found = 0;
    for (uint64_t a = 1; a < p && !found; a++) {
        Poly3 base = {a, 1, 0}; /* x + a */
        Poly3 pw = poly3_pow(base, e1, p);
        uint64_t g[4] = { (pw.c0 == 0) ? (p - 1ULL) : (pw.c0 - 1ULL), pw.c1, pw.c2, 0 };
        uint64_t f[4] = { 2ULL, 0, 0, 1ULL };
        int dg = poly_gcd(f, 3, g, 2, p);
        if (dg == 1) {
            /* x + f[0] = 0 => r1 = -f[0] */
            r1 = (f[0] == 0) ? 0 : (p - f[0]);
            found = 1;
        } else if (dg == 2) {
            /* (x^3 + 2) / (x^2 + f[1]*x + f[0]) = x - f[1] => r1 = f[1]! */
            r1 = f[1];
            found = 1;
        }
    }
    /* Remaining quadratic x^2 + r1*x + r1^2 = 0 => find omega via (x^3-1)/(x-1) or r1*omega */
    /* Wait: omega^2 + omega + 1 = 0 => find cube root of unity omega from z^{(p-1)/3} != 1 */
    uint64_t omega = 1;
    for (uint64_t z = 2; z < p; z++) {
        uint64_t w = powmod64(z, e1, p);
        if (w != 1ULL) { omega = w; break; }
    }
    uint64_t r2 = mulmod64(r1, omega, p);
    uint64_t r3 = mulmod64(r2, omega, p);
    if (mulmod64(mulmod64(r1, r1, p), r1, p) != neg2 ||
        mulmod64(mulmod64(r2, r2, p), r2, p) != neg2 ||
        mulmod64(mulmod64(r3, r3, p), r3, p) != neg2 ||
        r1 == r2 || r1 == r3 || r2 == r3) {
        fprintf(stderr, "CZ cubic root error for p=%u\n", p);
        exit(1);
    }
    roots[0] = (uint32_t)r1;
    roots[1] = (uint32_t)r2;
    roots[2] = (uint32_t)r3;
    return 3;
}

typedef struct { uint32_t p, r; } RootB;
typedef struct { uint32_t idx, p; } HitB;
typedef struct { HitB *arr; uint32_t cnt, cap; } HBufB;

static inline void hb_push(HBufB *b, uint32_t idx, uint32_t p) {
    if (b->cnt == b->cap) {
        b->cap = b->cap ? b->cap * 2 : 32768;
        b->arr = (HitB *)realloc(b->arr, (size_t)b->cap * sizeof(HitB));
    }
    b->arr[b->cnt].idx = idx;
    b->arr[b->cnt].p = p;
    b->cnt++;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <X_MAX> [out_blocks.tsv]\n", argv[0]);
        return 1;
    }
    uint64_t X_MAX = strtoull(argv[1], NULL, 10);
    FILE *fout = (argc >= 3) ? fopen(argv[2], "w") : stdout;
    if (!fout) { perror("fopen"); return 1; }

    struct timespec t0, t1, t2;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Independent byte sieve for primes <= X_MAX */
    uint32_t lim = (uint32_t)X_MAX;
    uint8_t *comp = (uint8_t *)calloc((size_t)lim + 1, 1);
    for (uint32_t i = 2; (uint64_t)i * i <= lim; i++) {
        if (!comp[i]) for (uint32_t j = i * i; j <= lim; j += i) comp[j] = 1;
    }
    uint32_t n_primes = 0;
    for (uint32_t i = 2; i <= lim; i++) if (!comp[i]) n_primes++;
    uint32_t *primes = (uint32_t *)malloc((size_t)n_primes * sizeof(uint32_t));
    uint32_t pk = 0;
    for (uint32_t i = 2; i <= lim; i++) if (!comp[i]) primes[pk++] = i;
    free(comp);

    /* Half-size sieve blocks: 500,000 (paired into 1,000,000 for output comparison) */
    const uint32_t HBLK = 500000U;
    uint32_t sm_p = 0;
    while (sm_p < n_primes && primes[sm_p] < HBLK) sm_p++;

    RootB *sm_r = (RootB *)malloc((size_t)(sm_p * 2 + 1024) * sizeof(RootB));
    uint32_t n_sm = 0;
    for (uint32_t i = 0; i < sm_p; i++) {
        uint32_t r3[3];
        int nr = cz_cubic_roots_neg2(primes[i], r3);
        for (int j = 0; j < nr; j++) { sm_r[n_sm].p = primes[i]; sm_r[n_sm].r = r3[j]; n_sm++; }
    }

    uint32_t lg_p = n_primes - sm_p;
    RootB *lg_r = (RootB *)malloc((size_t)(lg_p + lg_p / 4 + 65536) * sizeof(RootB));
    uint32_t n_lg = 0;
    #pragma omp parallel
    {
        RootB *loc = (RootB *)malloc(65536 * sizeof(RootB));
        uint32_t lc = 0;
        #pragma omp for schedule(dynamic, 4096)
        for (uint32_t i = sm_p; i < n_primes; i++) {
            uint32_t r3[3];
            int nr = cz_cubic_roots_neg2(primes[i], r3);
            for (int j = 0; j < nr; j++) {
                loc[lc].p = primes[i]; loc[lc].r = r3[j]; lc++;
                if (lc == 65536) {
                    uint32_t pos;
                    #pragma omp atomic capture
                    { pos = n_lg; n_lg += lc; }
                    memcpy(lg_r + pos, loc, (size_t)lc * sizeof(RootB));
                    lc = 0;
                }
            }
        }
        if (lc > 0) {
            uint32_t pos;
            #pragma omp atomic capture
            { pos = n_lg; n_lg += lc; }
            memcpy(lg_r + pos, loc, (size_t)lc * sizeof(RootB));
        }
        free(loc);
    }
    free(primes);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt_r = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    fprintf(stderr, "[975-B] CZ roots computed: sm=%u lg=%u total=%u in %.2fs\n", n_sm, n_lg, n_sm + n_lg, dt_r);

    u128 sq_bound = (u128)(X_MAX + 1ULL) * (u128)(X_MAX + 1ULL);
    uint64_t n_hblks = (X_MAX + HBLK - 1ULL) / HBLK;
    uint64_t total_T = 0, global_max_n = 0;
    uint32_t global_max_tau = 0;
    uint64_t c_c1=0, c_ap=0, c_mp=0, c_pp=0, c_sm=0, c_sq=0;
    uint64_t global_hash = 0xcbf29ce484222325ULL;

    /* Super-batches of 40 half-blocks (= 20 full 1M blocks = 20M ints) */
    const uint64_t SB = 40;
    for (uint64_t b0 = 0; b0 < n_hblks; b0 += SB) {
        uint64_t b1 = b0 + SB;
        if (b1 > n_hblks) b1 = n_hblks;
        uint64_t nb = b1 - b0;
        uint64_t sb_lo = b0 * HBLK + 1ULL;
        uint64_t sb_hi = b1 * HBLK;
        if (sb_hi > X_MAX) sb_hi = X_MAX;

        HBufB *hbs = (HBufB *)calloc((size_t)nb, sizeof(HBufB));
        for (uint32_t i = 0; i < n_lg; i++) {
            uint64_t p = lg_r[i].p, r = lg_r[i].r;
            uint64_t first = (r >= sb_lo) ? r : (r + ((sb_lo - r + p - 1ULL) / p) * p);
            for (uint64_t n = first; n <= sb_hi; n += p) {
                uint64_t bi = (n - sb_lo) / HBLK;
                uint32_t off = (uint32_t)((n - sb_lo) - bi * HBLK);
                hb_push(&hbs[bi], off, (uint32_t)p);
            }
        }

        /* Store tau arrays? No, process pairs of half-blocks so hash matches 1M blocks directly! */
        uint64_t n_pairs = (nb + 1ULL) / 2ULL;
        uint64_t p_T[20]={0}, p_h[20]={0}, p_mn[20]={0};
        uint32_t p_mt[20]={0};
        uint64_t p_c1[20]={0}, p_ap[20]={0}, p_mp[20]={0}, p_pp[20]={0}, p_sm[20]={0}, p_sq[20]={0};

        #pragma omp parallel for schedule(dynamic, 1)
        for (uint64_t pi = 0; pi < n_pairs; pi++) {
            uint64_t h0 = pi * 2ULL;
            uint64_t h1 = h0 + 1ULL;
            uint64_t sT = 0, bh64 = 0xcbf29ce484222325ULL;
            uint32_t mt = 0; uint64_t mn = 0;
            uint64_t lc1=0, lap=0, lmp=0, lpp=0, lsm=0, lsq=0;

            for (uint64_t bi = h0; bi <= h1 && bi < nb; bi++) {
                uint64_t L = sb_lo + bi * HBLK;
                uint64_t R = L + HBLK - 1ULL;
                if (R > X_MAX) R = X_MAX;
                uint32_t len = (uint32_t)(R - L + 1ULL);

                u128 *cof = (u128 *)malloc((size_t)len * sizeof(u128));
                uint32_t *tau = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
                for (uint32_t j = 0; j < len; j++) {
                    u128 n = (u128)(L + j);
                    cof[j] = n * n * n + 2;
                    tau[j] = 1U;
                }
                for (uint32_t i = 0; i < n_sm; i++) {
                    uint64_t p = sm_r[i].p, r = sm_r[i].r;
                    uint64_t first = (r >= L) ? r : (r + ((L - r + p - 1ULL) / p) * p);
                    for (uint64_t n = first; n <= R; n += p) {
                        uint32_t off = (uint32_t)(n - L);
                        u128 c = cof[off]; uint32_t e = 0;
                        while (c % p == 0) { c /= p; e++; }
                        cof[off] = c; tau[off] *= (e + 1U);
                    }
                }
                const HitB *bh = hbs[bi].arr;
                uint32_t bhc = hbs[bi].cnt;
                for (uint32_t h = 0; h < bhc; h++) {
                    uint32_t off = bh[h].idx, p = bh[h].p;
                    u128 c = cof[off]; uint32_t e = 0;
                    while (c % p == 0) { c /= p; e++; }
                    cof[off] = c; tau[off] *= (e + 1U);
                }
                for (uint32_t j = 0; j < len; j++) {
                    u128 c = cof[j]; uint32_t tv = tau[j];
                    if (c == 1) lc1++;
                    else if (c < sq_bound) { tv *= 2U; lap++; }
                    else if (is_square128(c)) { tv *= 3U; lsq++; }
                    else if (c < ((u128)1 << 64)) {
                        if (is_prime64((uint64_t)c)) { tv *= 2U; lmp++; }
                        else { tv *= 4U; lsm++; }
                    } else {
                        if (!mr128_r32(c)) { tv *= 4U; lsm++; }
                        else if (c < PSI_13) { tv *= 2U; lmp++; }
                        else {
                            if (!pocklington_b(c, L + j)) {
                                fprintf(stderr, "FATAL B: Pocklington failed at n=%llu\n", (unsigned long long)(L + j));
                                exit(2);
                            }
                            tv *= 2U; lpp++;
                        }
                    }
                    sT += tv;
                    if (L == 1ULL) {
                        uint64_t nv = L + j;
                        if (nv == 100 || nv == 1000 || nv == 10000 || nv == 100000 || nv == 200000 || nv == 500000) {
                            fprintf(fout, "SUB\t%llu\t%llu\n", (unsigned long long)nv, (unsigned long long)sT);
                        }
                    }
                    if (tv > mt) { mt = tv; mn = L + j; }
                    bh64 ^= ((uint64_t)(L + j) << 20) ^ (uint64_t)tv;
                    bh64 *= 0x100000001b3ULL;
                }
                free(cof); free(tau);
            }
            p_T[pi] = sT; p_h[pi] = bh64; p_mt[pi] = mt; p_mn[pi] = mn;
            p_c1[pi]=lc1; p_ap[pi]=lap; p_mp[pi]=lmp; p_pp[pi]=lpp; p_sm[pi]=lsm; p_sq[pi]=lsq;
        }

        for (uint64_t pi = 0; pi < n_pairs; pi++) {
            uint64_t L = sb_lo + pi * 2ULL * HBLK;
            uint64_t R = L + 2ULL * HBLK - 1ULL;
            if (R > X_MAX) R = X_MAX;
            total_T += p_T[pi];
            c_c1 += p_c1[pi]; c_ap += p_ap[pi]; c_mp += p_mp[pi];
            c_pp += p_pp[pi]; c_sm += p_sm[pi]; c_sq += p_sq[pi];
            if (p_mt[pi] > global_max_tau) { global_max_tau = p_mt[pi]; global_max_n = p_mn[pi]; }
            global_hash ^= p_h[pi];
            global_hash *= 0x100000001b3ULL;
            fprintf(fout, "BLK\t%llu\t%llu\t%llu\t%llu\t%016llx\t%u\t%llu\n",
                    (unsigned long long)L, (unsigned long long)R,
                    (unsigned long long)p_T[pi], (unsigned long long)total_T,
                    (unsigned long long)p_h[pi], p_mt[pi], (unsigned long long)p_mn[pi]);
        }
        for (uint64_t bi = 0; bi < nb; bi++) free(hbs[bi].arr);
        free(hbs);
    }

    clock_gettime(CLOCK_MONOTONIC, &t2);
    double dt = (t2.tv_sec - t0.tv_sec) + (t2.tv_nsec - t0.tv_nsec) * 1e-9;
    fprintf(fout, "FINAL\tX=%llu\tT=%llu\tmax_tau=%u\tmax_n=%llu\tc1=%llu\tauto_p=%llu\tmr_p=%llu\tpock_p=%llu\tsemi=%llu\tsq=%llu\thash=%016llx\telapsed=%.3f\n",
            (unsigned long long)X_MAX, (unsigned long long)total_T, global_max_tau, (unsigned long long)global_max_n,
            (unsigned long long)c_c1, (unsigned long long)c_ap, (unsigned long long)c_mp,
            (unsigned long long)c_pp, (unsigned long long)c_sm, (unsigned long long)c_sq,
            (unsigned long long)global_hash, dt);
    fprintf(stderr, "[975-B] X=%llu T=%llu max_tau=%u@%llu pock=%llu hash=%016llx elapsed=%.2fs\n",
            (unsigned long long)X_MAX, (unsigned long long)total_T, global_max_tau, (unsigned long long)global_max_n,
            (unsigned long long)c_pp, (unsigned long long)global_hash, dt);

    free(sm_r); free(lg_r);
    if (fout != stdout) fclose(fout);
    return 0;
}
