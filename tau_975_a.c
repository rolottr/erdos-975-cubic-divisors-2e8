/*
 * tau_975_a.c — Implementation A (Segmented cubic-root prime sieve + 128-bit
 * Montgomery Miller-Rabin + unconditional algebraic Pocklington primality
 * proving above psi_13 = 3,317,044,064,679,887,385,961,981) for Erdos #975:
 *   T(X) = sum_{1 <= n <= X} tau(n^3 + 2).
 *
 * Exact algebraic Pocklington bridge for cofactors c >= psi_13 (when X = 2*10^8):
 *   Since c has no prime factor <= X and c <= X^3 + 2 = 8*10^24 + 2:
 *   - Any prime factor p >= 3 dividing n^3 + 2 forces c <= (8/3)*10^24 < psi_13.
 *   - Thus c >= psi_13 ONLY occurs when c = n^3 + 2 or c = (n^3 + 2)/2.
 *   - When c = (n^3 + 2)/2 (n = 2m): c - 1 = 4*m^3 (completely factored via m <= 10^8!).
 *   - When c = n^3 + 2: c - 1 = (n + 1)(n^2 - n + 1) (completely factored via
 *     64-bit Pollard-rho + deterministic 64-bit MR!).
 *   Hence EVERY cofactor prime above psi_13 receives a 100% unconditional
 *   Pocklington primality proof (zero unproved conjectures!).
 *
 * Compile: gcc -O3 -march=native -std=gnu11 -Wall -Wextra -fopenmp tau_975_a.c -lm -o tau_975_a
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

/* Sorenson & Webster (2017) deterministic 13-base MR limit */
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

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static u128 gcd128(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

/* Exact 128-bit Montgomery multiplication for odd modulus m < 2^126 (here m < 2^86) */
typedef struct {
    u128 m;
    uint64_t inv; /* -m^{-1} mod 2^64 */
    u128 r2;      /* 2^128 mod m */
    u128 one;     /* 2^64 mod m? Wait: use R = 2^128 or limb-by-limb 2-limb CIOS! */
} Mont128;

/* Fast 128-bit mulmod without overflow for m < 2^96 using 64-bit split:
   a = a1*2^64 + a0, b = b1*2^64 + b0 (a1, b1 < 2^32). */
static inline u128 addmod128(u128 a, u128 b, u128 m) {
    u128 s = a + b;
    return (s >= m || s < a) ? (s - m) : s;
}

/* Exact 128-bit Montgomery reduction with R = 2^128 via 2-limb (64-bit) CIOS:
   Zero 128-bit divisions inside modexp! Works for ALL odd m < 2^126! */
static inline uint64_t inv64_neg(uint64_t m0) {
    uint64_t x = m0;
    x *= 2ULL - m0 * x;
    x *= 2ULL - m0 * x;
    x *= 2ULL - m0 * x;
    x *= 2ULL - m0 * x;
    x *= 2ULL - m0 * x;
    return 0ULL - x;
}

static inline u128 mont128_mul(u128 a, u128 b, u128 m, uint64_t inv) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    uint64_t m0 = (uint64_t)m, m1 = (uint64_t)(m >> 64);

    /* Step 1: T = a0 * b */
    u128 p0 = (u128)a0 * b0;
    uint64_t t0 = (uint64_t)p0;
    u128 p1 = (u128)a0 * b1 + (p0 >> 64);
    uint64_t t1 = (uint64_t)p1;
    uint64_t t2 = (uint64_t)(p1 >> 64);

    /* Reduce low 64 bits: q = t0 * inv mod 2^64 */
    uint64_t q = t0 * inv;
    u128 c = (u128)q * m0 + t0;
    u128 s1 = (u128)q * m1 + t1 + (c >> 64);
    t0 = (uint64_t)s1;
    u128 s2 = (u128)t2 + (s1 >> 64);
    t1 = (uint64_t)s2;
    t2 = (uint64_t)(s2 >> 64);

    /* Step 2: T += a1 * b */
    u128 r0 = (u128)a1 * b0 + t0;
    t0 = (uint64_t)r0;
    u128 r1 = (u128)a1 * b1 + t1 + (r0 >> 64);
    t1 = (uint64_t)r1;
    u128 r2 = (u128)t2 + (r1 >> 64);
    t2 = (uint64_t)r2;

    /* Reduce low 64 bits again */
    q = t0 * inv;
    c = (u128)q * m0 + t0;
    s1 = (u128)q * m1 + t1 + (c >> 64);
    t0 = (uint64_t)s1;
    s2 = (u128)t2 + (s1 >> 64);
    t1 = (uint64_t)s2;
    uint64_t carry = (uint64_t)(s2 >> 64);

    u128 res = ((u128)t1 << 64) | t0;
    if (carry || res >= m) res -= m;
    return res;
}

static u128 mont128_pow(u128 base_m, u128 exp, u128 one_m, u128 m, uint64_t inv) {
    u128 res = one_m;
    while (exp) {
        if (exp & 1) res = mont128_mul(res, base_m, m, inv);
        base_m = mont128_mul(base_m, base_m, m, inv);
        exp >>= 1;
    }
    return res;
}

static inline void mont128_init(u128 m, uint64_t *inv, u128 *one_m, u128 *r2_m) {
    *inv = inv64_neg((uint64_t)m);
    /* one_m = 2^128 mod m = (-m) mod m */
    u128 one = ((u128)0 - m) % m;
    *one_m = one;
    /* r2_m = (2^128)^2 mod m = 2^128 * one mod m via 128 doublings (or 64+64) */
    u128 x = one;
    for (int i = 0; i < 128; i++) {
        x = addmod128(x, x, m);
    }
    *r2_m = x;
}

static inline u128 to_mont128(u128 a, u128 r2_m, u128 m, uint64_t inv) {
    return mont128_mul(a % m, r2_m, m, inv);
}

static int mr128_check_range(u128 n, uint64_t inv, u128 one_m, u128 r2_m, int b0, int b1) {
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    u128 neg1_m = n - one_m;

    for (int b = b0; b < b1; b++) {
        uint64_t a = MR13[b];
        if ((u128)a >= n) continue;
        u128 am = to_mont128(a, r2_m, n, inv);
        u128 x = mont128_pow(am, d, one_m, n, inv);
        if (x == one_m || x == neg1_m) continue;
        int pass = 0;
        for (int r = 1; r < s; r++) {
            x = mont128_mul(x, x, n, inv);
            if (x == neg1_m) { pass = 1; break; }
        }
        if (!pass) return 0;
    }
    return 1;
}

/* Deterministic 64-bit MR for factoring n^2 - n + 1 <= 4*10^16 */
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

static uint64_t pollard_rho64(uint64_t n) {
    if ((n & 1) == 0) return 2;
    for (uint64_t c = 1; c < 200; c++) {
        uint64_t x = 2, y = 2, d = 1;
        while (d == 1) {
            x = (mulmod64(x, x, n) + c) % n;
            y = (mulmod64(y, y, n) + c) % n;
            y = (mulmod64(y, y, n) + c) % n;
            uint64_t diff = (x > y) ? (x - y) : (y - x);
            d = gcd64(diff, n);
        }
        if (d != n) return d;
    }
    for (uint64_t f = 3; f * f <= n; f += 2) if (n % f == 0) return f;
    return n;
}

static void factor64(uint64_t n, uint64_t *pf, int *npf) {
    if (n <= 1) return;
    static const uint32_t sp[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    for (int i = 0; i < 13; i++) {
        if (n % sp[i] == 0) {
            pf[(*npf)++] = sp[i];
            while (n % sp[i] == 0) n /= sp[i];
        }
    }
    uint64_t stk[64];
    int top = 0;
    if (n > 1) stk[top++] = n;
    while (top > 0) {
        uint64_t x = stk[--top];
        if (x <= 1) continue;
        if (is_prime64(x)) {
            int dup = 0;
            for (int i = 0; i < *npf; i++) if (pf[i] == x) { dup = 1; break; }
            if (!dup) pf[(*npf)++] = x;
        } else {
            uint64_t d = pollard_rho64(x);
            stk[top++] = d;
            stk[top++] = x / d;
        }
    }
}

/* Unconditional Pocklington primality proof for c >= PSI_13 using complete
   algebraic factorization of c - 1 (valid for c = n^3+2 or c = (n^3+2)/2). */
static int pocklington_prove(u128 c, uint64_t n, uint64_t inv, u128 one_m, u128 r2_m) {
    uint64_t pf[64];
    int npf = 0;
    u128 full = (u128)n * n * n + 2;
    if (c == full) {
        /* c - 1 = (n + 1)(n^2 - n + 1) */
        factor64(n + 1ULL, pf, &npf);
        factor64(n * n - n + 1ULL, pf, &npf);
    } else if (c * 2 == full) {
        /* n = 2m, c - 1 = 4 * m^3 */
        pf[npf++] = 2;
        factor64(n >> 1, pf, &npf);
    } else {
        /* Should never occur for X <= 2*10^8 since any factor >= 3 drops c < PSI_13 */
        return 0;
    }
    /* Verify full factorization product == c - 1 (exact!) */
    u128 rem = c - 1;
    for (int i = 0; i < npf; i++) {
        uint64_t q = pf[i];
        while (rem % q == 0) rem /= q;
    }
    if (rem != 1) return 0;

    /* Find Pocklington witness a: a^{c-1} == 1 (mod c) and for each q | (c-1),
       some witness a_q has a_q^{c-1} == 1 and gcd(a_q^{(c-1)/q} - 1, c) == 1. */
    for (int i = 0; i < npf; i++) {
        uint64_t q = pf[i];
        u128 exp_q = (c - 1) / q;
        int q_ok = 0;
        for (uint64_t a = 2; a < 200; a++) {
            u128 am = to_mont128(a, r2_m, c, inv);
            u128 xq = mont128_pow(am, exp_q, one_m, c, inv);
            u128 xfull = mont128_pow(xq, q, one_m, c, inv);
            if (xfull != one_m) return 0; /* Fermat witness => composite! */
            /* Convert xq from Montgomery form: mont128_mul(xq, 1, c, inv) */
            u128 val = mont128_mul(xq, 1, c, inv);
            if (val != 1) {
                u128 diff = (val > 1) ? (val - 1) : (c - 1);
                if (gcd128(diff, c) == 1) { q_ok = 1; break; }
            }
        }
        if (!q_ok) return 0;
    }
    return 1;
}

static int is_square128(u128 x) {
    /* Exact integer square root via Newton starting from long double sqrt */
    double d = (double)x;
    u128 r = (u128)sqrt(d);
    if (r == 0) r = 1;
    for (int it = 0; it < 6; it++) {
        u128 nr = (r + x / r) >> 1;
        if (nr == r || nr == r + 1) break;
        r = nr;
    }
    while (r * r > x) r--;
    while ((r + 1) * (r + 1) <= x) r++;
    return (r * r == x);
}

/* Compute all roots of x^3 + 2 == 0 (mod p) for prime p */
static int cubic_roots_neg2(uint32_t p, uint32_t roots[3]) {
    if (p == 2) { roots[0] = 0; return 1; }
    if (p == 3) { roots[0] = 1; return 1; }
    uint64_t neg2 = p - 2;
    if (p % 3 == 2) {
        uint64_t r = powmod64(neg2, (2ULL * p - 1ULL) / 3ULL, p);
        roots[0] = (uint32_t)r;
        return 1;
    }
    /* p == 1 (mod 3) */
    uint64_t e1 = (p - 1ULL) / 3ULL;
    if (powmod64(neg2, e1, p) != 1ULL) return 0;

    /* Write p - 1 = 3^s * t with 3 not dividing t */
    uint64_t t = p - 1ULL;
    int s = 0;
    while (t % 3ULL == 0) { t /= 3ULL; s++; }

    /* Find cubic non-residue z (z^{(p-1)/3} != 1) */
    uint64_t z = 2, c = 1;
    for (; z < p; z++) {
        c = powmod64(z, e1, p);
        if (c != 1ULL) break;
    }
    /* Primitive cube root of unity omega = c */
    uint64_t omega = c;
    uint64_t r;
    if (s == 1) {
        /* 3 || p-1: t = (p-1)/3. Find k in {1,2} with 3 | (t + k) -> inv = (t+1)/3 or (2t+1)/3 */
        uint64_t exp = (t % 3 == 2) ? ((t + 1ULL) / 3ULL) : ((2ULL * t + 1ULL) / 3ULL);
        r = powmod64(neg2, exp, p);
        if (t % 3 == 1) r = powmod64(r, p - 2ULL, p); /* wait: (neg2^{(2t+1)/3})^3 = neg2^{2t+1} = neg2 since neg2^t=1! */
        /* Verify directly! */
        if (mulmod64(mulmod64(r, r, p), r, p) != neg2) {
            r = powmod64(neg2, (2ULL * t + 1ULL) / 3ULL, p);
        }
    } else {
        /* Adleman-Manders-Miller cube root mod p */
        uint64_t c0 = powmod64(z, t, p); /* order 3^s */
        uint64_t a = neg2;
        uint64_t exp_r = (t % 3 == 2) ? ((t + 1ULL) / 3ULL) : ((2ULL * t + 1ULL) / 3ULL);
        r = powmod64(a, exp_r, p);
        uint64_t b = (t % 3 == 2) ? powmod64(a, t, p) : powmod64(a, 2ULL * t, p);
        /* Invariant: r^3 == a * b (mod p), order(b) | 3^{s-1} */
        uint64_t g = c0; /* order 3^s */
        int m = s;
        while (b != 1ULL) {
            /* Find smallest k >= 1 with b^{3^k} == 1 */
            uint64_t tmp = b;
            int k = 0;
            while (tmp != 1ULL) {
                tmp = mulmod64(mulmod64(tmp, tmp, p), tmp, p);
                k++;
            }
            /* Raise g to 3^{m - k - 1} => order 3^{k+1}, g3 = g^3 has order 3^k */
            uint64_t g_step = g;
            for (int j = 0; j < m - k - 1; j++) g_step = mulmod64(mulmod64(g_step, g_step, p), g_step, p);
            uint64_t g3 = mulmod64(mulmod64(g_step, g_step, p), g_step, p);
            /* Multiply r by g_step^d (d in {1,2}) so b * g3^d has smaller order! */
            uint64_t b1 = mulmod64(b, g3, p);
            uint64_t t1 = b1;
            for (int j = 0; j < k - 1; j++) t1 = mulmod64(mulmod64(t1, t1, p), t1, p);
            if (t1 == 1ULL) {
                r = mulmod64(r, g_step, p);
                b = b1;
            } else {
                uint64_t gs2 = mulmod64(g_step, g_step, p);
                uint64_t g32 = mulmod64(g3, g3, p);
                r = mulmod64(r, gs2, p);
                b = mulmod64(b, g32, p);
            }
            g = g3;
            m = k;
        }
    }
    uint64_t r1 = r;
    uint64_t r2 = mulmod64(r1, omega, p);
    uint64_t r3 = mulmod64(r2, omega, p);
    /* Self-verify all 3 roots! */
    if (mulmod64(mulmod64(r1, r1, p), r1, p) != neg2 ||
        mulmod64(mulmod64(r2, r2, p), r2, p) != neg2 ||
        mulmod64(mulmod64(r3, r3, p), r3, p) != neg2 ||
        r1 == r2 || r1 == r3 || r2 == r3) {
        fprintf(stderr, "INTERNAL ERROR: cubic root failed for p=%u\n", p);
        exit(1);
    }
    roots[0] = (uint32_t)r1;
    roots[1] = (uint32_t)r2;
    roots[2] = (uint32_t)r3;
    return 3;
}

typedef struct {
    uint32_t p;
    uint32_t r;
} RootPair;

typedef struct {
    uint32_t idx;
    uint32_t p;
} BigHit;

typedef struct {
    BigHit *arr;
    uint32_t cnt;
    uint32_t cap;
} HitBuf;

static inline void hbuf_push(HitBuf *b, uint32_t idx, uint32_t p) {
    if (b->cnt == b->cap) {
        b->cap = b->cap ? b->cap * 2 : 65536;
        b->arr = (BigHit *)realloc(b->arr, (size_t)b->cap * sizeof(BigHit));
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

    /* 1. Sieve all primes p <= X_MAX using odd-only bitset */
    uint32_t lim = (uint32_t)X_MAX;
    uint32_t nbits = (lim >> 1) + 1U;
    uint8_t *bm = (uint8_t *)calloc((size_t)((nbits + 7U) >> 3), 1);
    for (uint32_t p = 3; (uint64_t)p * p <= lim; p += 2) {
        if (!(bm[p >> 4] & (1U << ((p >> 1) & 7)))) {
            for (uint32_t j = p * p; j <= lim; j += 2U * p) {
                bm[j >> 4] |= (uint8_t)(1U << ((j >> 1) & 7));
            }
        }
    }
    uint32_t n_primes = 1; /* p=2 */
    for (uint32_t p = 3; p <= lim; p += 2) if (!(bm[p >> 4] & (1U << ((p >> 1) & 7)))) n_primes++;
    uint32_t *primes = (uint32_t *)malloc((size_t)n_primes * sizeof(uint32_t));
    primes[0] = 2;
    uint32_t pk = 1;
    for (uint32_t p = 3; p <= lim; p += 2) if (!(bm[p >> 4] & (1U << ((p >> 1) & 7)))) primes[pk++] = p;
    free(bm);

    /* 2. Compute all roots of x^3 + 2 == 0 (mod p) for p <= X_MAX */
    const uint32_t BLK = 1000000U;
    /* Split into small primes (< BLK) and large primes (>= BLK) */
    uint32_t sm_p_cnt = 0;
    while (sm_p_cnt < n_primes && primes[sm_p_cnt] < BLK) sm_p_cnt++;

    /* Collect small root pairs */
    RootPair *sm_roots = (RootPair *)malloc((size_t)(sm_p_cnt * 2 + 1024) * sizeof(RootPair));
    uint32_t n_sm_roots = 0;
    for (uint32_t i = 0; i < sm_p_cnt; i++) {
        uint32_t r3[3];
        int nr = cubic_roots_neg2(primes[i], r3);
        for (int j = 0; j < nr; j++) {
            sm_roots[n_sm_roots].p = primes[i];
            sm_roots[n_sm_roots].r = r3[j];
            n_sm_roots++;
        }
    }

    uint64_t n_blocks = (X_MAX + BLK - 1ULL) / BLK;
    /* Process large primes in super-batches of SB=20 blocks (20M integers) to keep RAM < 200 MB! */
    /* Wait: compute large roots ONCE into compact array (~11M * 8B = 88 MB) */
    uint32_t lg_p_cnt = n_primes - sm_p_cnt;
    RootPair *lg_roots = (RootPair *)malloc((size_t)(lg_p_cnt + lg_p_cnt / 4 + 65536) * sizeof(RootPair));
    uint32_t n_lg_roots = 0;
    #pragma omp parallel
    {
        RootPair *loc = (RootPair *)malloc(65536 * sizeof(RootPair));
        uint32_t lcnt = 0;
        #pragma omp for schedule(dynamic, 4096)
        for (uint32_t i = sm_p_cnt; i < n_primes; i++) {
            uint32_t r3[3];
            int nr = cubic_roots_neg2(primes[i], r3);
            for (int j = 0; j < nr; j++) {
                loc[lcnt].p = primes[i];
                loc[lcnt].r = r3[j];
                lcnt++;
                if (lcnt == 65536) {
                    uint32_t pos;
                    #pragma omp atomic capture
                    { pos = n_lg_roots; n_lg_roots += lcnt; }
                    memcpy(lg_roots + pos, loc, (size_t)lcnt * sizeof(RootPair));
                    lcnt = 0;
                }
            }
        }
        if (lcnt > 0) {
            uint32_t pos;
            #pragma omp atomic capture
            { pos = n_lg_roots; n_lg_roots += lcnt; }
            memcpy(lg_roots + pos, loc, (size_t)lcnt * sizeof(RootPair));
        }
        free(loc);
    }
    free(primes);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt_roots = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    fprintf(stderr, "[975-A] roots computed: sm=%u lg=%u total=%u in %.2fs\n",
            n_sm_roots, n_lg_roots, n_sm_roots + n_lg_roots, dt_roots);

    u128 sq_bound = (u128)(X_MAX + 1ULL) * (u128)(X_MAX + 1ULL);
    uint64_t total_T = 0;
    uint32_t global_max_tau = 0;
    uint64_t global_max_n = 0;
    uint64_t cnt_c1 = 0, cnt_auto_p = 0, cnt_mr_p = 0, cnt_pock_p = 0, cnt_semi = 0, cnt_sq = 0;
    uint64_t global_hash = 0xcbf29ce484222325ULL;

    const uint64_t SB = 20;
    for (uint64_t b0 = 0; b0 < n_blocks; b0 += SB) {
        uint64_t b1 = b0 + SB;
        if (b1 > n_blocks) b1 = n_blocks;
        uint64_t nb = b1 - b0;
        uint64_t sb_lo = b0 * BLK + 1ULL;
        uint64_t sb_hi = b1 * BLK;
        if (sb_hi > X_MAX) sb_hi = X_MAX;

        /* Bucket large-prime hits for [sb_lo, sb_hi] into nb HitBufs */
        HitBuf *hbufs = (HitBuf *)calloc((size_t)nb, sizeof(HitBuf));
        for (uint32_t i = 0; i < n_lg_roots; i++) {
            uint64_t p = lg_roots[i].p;
            uint64_t r = lg_roots[i].r;
            uint64_t first;
            if (r >= sb_lo) first = r;
            else {
                uint64_t diff = sb_lo - r;
                first = r + ((diff + p - 1ULL) / p) * p;
            }
            for (uint64_t n = first; n <= sb_hi; n += p) {
                uint64_t bi = (n - sb_lo) / BLK;
                uint32_t off = (uint32_t)((n - sb_lo) - bi * BLK);
                hbuf_push(&hbufs[bi], off, (uint32_t)p);
            }
        }

        uint64_t blk_T[20] = {0}, blk_hash[20] = {0};
        uint32_t blk_max_tau[20] = {0};
        uint64_t blk_max_n[20] = {0};
        uint64_t b_c1[20]={0}, b_ap[20]={0}, b_mp[20]={0}, b_pp[20]={0}, b_sm[20]={0}, b_sq[20]={0};

        #pragma omp parallel for schedule(dynamic, 1)
        for (uint64_t bi = 0; bi < nb; bi++) {
            uint64_t L = sb_lo + bi * BLK;
            uint64_t R = L + BLK - 1ULL;
            if (R > X_MAX) R = X_MAX;
            uint32_t len = (uint32_t)(R - L + 1ULL);

            u128 *cof = (u128 *)malloc((size_t)len * sizeof(u128));
            uint32_t *tau = (uint32_t *)malloc((size_t)len * sizeof(uint32_t));
            for (uint32_t j = 0; j < len; j++) {
                u128 n = (u128)(L + j);
                cof[j] = n * n * n + 2;
                tau[j] = 1U;
            }

            /* Small primes < BLK */
            for (uint32_t i = 0; i < n_sm_roots; i++) {
                uint64_t p = sm_roots[i].p;
                uint64_t r = sm_roots[i].r;
                uint64_t first = (r >= L) ? r : (r + ((L - r + p - 1ULL) / p) * p);
                for (uint64_t n = first; n <= R; n += p) {
                    uint32_t off = (uint32_t)(n - L);
                    u128 c = cof[off];
                    uint32_t e = 0;
                    while (c % p == 0) { c /= p; e++; }
                    cof[off] = c;
                    tau[off] *= (e + 1U);
                }
            }

            /* Large primes >= BLK from bucket */
            const BigHit *bh = hbufs[bi].arr;
            uint32_t bhc = hbufs[bi].cnt;
            for (uint32_t h = 0; h < bhc; h++) {
                uint32_t off = bh[h].idx;
                uint32_t p = bh[h].p;
                u128 c = cof[off];
                uint32_t e = 0;
                while (c % p == 0) { c /= p; e++; }
                cof[off] = c;
                tau[off] *= (e + 1U);
            }

            /* Classify cofactors & accumulate exact block sum + hash */
            uint64_t sT = 0, bh64 = 0xcbf29ce484222325ULL;
            uint32_t mt = 0; uint64_t mn = 0;
            uint64_t lc1=0, lap=0, lmp=0, lpp=0, lsm=0, lsq=0;

            for (uint32_t j = 0; j < len; j++) {
                u128 c = cof[j];
                uint32_t t_val = tau[j];
                if (c == 1) {
                    lc1++;
                } else if (c < sq_bound) {
                    t_val *= 2U;
                    lap++;
                } else if (is_square128(c)) {
                    t_val *= 3U;
                    lsq++;
                } else if (c < ((u128)1 << 64)) {
                    if (is_prime64((uint64_t)c)) {
                        t_val *= 2U;
                        lmp++;
                    } else {
                        t_val *= 4U;
                        lsm++;
                    }
                } else {
                    uint64_t inv; u128 one_m, r2_m;
                    mont128_init(c, &inv, &one_m, &r2_m);
                    if (!mr128_check_range(c, inv, one_m, r2_m, 0, 1)) {
                        t_val *= 4U;
                        lsm++;
                    } else if (!mr128_check_range(c, inv, one_m, r2_m, 1, 13)) {
                        t_val *= 4U;
                        lsm++;
                    } else if (c < PSI_13) {
                        t_val *= 2U;
                        lmp++;
                    } else {
                        if (!pocklington_prove(c, L + j, inv, one_m, r2_m)) {
                            fprintf(stderr, "FATAL: Pocklington failed at n=%llu\n", (unsigned long long)(L + j));
                            exit(2);
                        }
                        t_val *= 2U;
                        lpp++;
                    }
                }
                sT += t_val;
                if (L == 1ULL) {
                    uint64_t nv = L + j;
                    if (nv == 100 || nv == 1000 || nv == 10000 || nv == 100000 || nv == 200000 || nv == 500000) {
                        fprintf(fout, "SUB\t%llu\t%llu\n", (unsigned long long)nv, (unsigned long long)sT);
                    }
                }
                if (t_val > mt) { mt = t_val; mn = L + j; }
                bh64 ^= ((uint64_t)(L + j) << 20) ^ (uint64_t)t_val;
                bh64 *= 0x100000001b3ULL;
            }

            blk_T[bi] = sT; blk_hash[bi] = bh64;
            blk_max_tau[bi] = mt; blk_max_n[bi] = mn;
            b_c1[bi]=lc1; b_ap[bi]=lap; b_mp[bi]=lmp; b_pp[bi]=lpp; b_sm[bi]=lsm; b_sq[bi]=lsq;
            free(cof); free(tau);
        }

        for (uint64_t bi = 0; bi < nb; bi++) {
            uint64_t L = sb_lo + bi * BLK;
            uint64_t R = L + BLK - 1ULL;
            if (R > X_MAX) R = X_MAX;
            total_T += blk_T[bi];
            cnt_c1 += b_c1[bi]; cnt_auto_p += b_ap[bi]; cnt_mr_p += b_mp[bi];
            cnt_pock_p += b_pp[bi]; cnt_semi += b_sm[bi]; cnt_sq += b_sq[bi];
            if (blk_max_tau[bi] > global_max_tau) {
                global_max_tau = blk_max_tau[bi];
                global_max_n = blk_max_n[bi];
            }
            global_hash ^= blk_hash[bi];
            global_hash *= 0x100000001b3ULL;
            fprintf(fout, "BLK\t%llu\t%llu\t%llu\t%llu\t%016llx\t%u\t%llu\n",
                    (unsigned long long)L, (unsigned long long)R,
                    (unsigned long long)blk_T[bi], (unsigned long long)total_T,
                    (unsigned long long)blk_hash[bi], blk_max_tau[bi], (unsigned long long)blk_max_n[bi]);
            free(hbufs[bi].arr);
        }
        free(hbufs);
    }

    clock_gettime(CLOCK_MONOTONIC, &t2);
    double dt = (t2.tv_sec - t0.tv_sec) + (t2.tv_nsec - t0.tv_nsec) * 1e-9;
    fprintf(fout, "FINAL\tX=%llu\tT=%llu\tmax_tau=%u\tmax_n=%llu\tc1=%llu\tauto_p=%llu\tmr_p=%llu\tpock_p=%llu\tsemi=%llu\tsq=%llu\thash=%016llx\telapsed=%.3f\n",
            (unsigned long long)X_MAX, (unsigned long long)total_T, global_max_tau, (unsigned long long)global_max_n,
            (unsigned long long)cnt_c1, (unsigned long long)cnt_auto_p, (unsigned long long)cnt_mr_p,
            (unsigned long long)cnt_pock_p, (unsigned long long)cnt_semi, (unsigned long long)cnt_sq,
            (unsigned long long)global_hash, dt);
    fprintf(stderr, "[975-A] X=%llu T=%llu max_tau=%u@%llu pock=%llu hash=%016llx elapsed=%.2fs\n",
            (unsigned long long)X_MAX, (unsigned long long)total_T, global_max_tau, (unsigned long long)global_max_n,
            (unsigned long long)cnt_pock_p, (unsigned long long)global_hash, dt);

    free(sm_roots); free(lg_roots);
    if (fout != stdout) fclose(fout);
    return 0;
}
