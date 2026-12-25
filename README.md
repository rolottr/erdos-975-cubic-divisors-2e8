# Erdős Problem #975 — dual-verified exact cubic divisor sum $\sum_{n \le X} \tau(n^3 + 2)$ through $X = 2 \times 10^8$

> **Scope, up front.** This is a **partial computational result**. Erdős Problem
> [#975](https://www.erdosproblems.com/975) is **open** for every irreducible integer
> polynomial of degree $\ge 3$ and asks whether $\sum_{n \le X} \tau(f(n)) \sim c(f) X \log X$.
> Nothing asymptotic is proved here. What is certified here is a **100% dual-verified,
> unconditionally proved exact evaluation of $T(X) = \sum_{1 \le n \le X} \tau(n^3 + 2)$ for
> every $1 \le n \le \text{<!-- const:X_MAX -->200000000<!-- /const -->}$** (**2× beyond** `jartox11`'s
> December 22, 2026 $10^8$ frontier `hn6h5c`, and **1,000× beyond** the erdosproblemaday.com
> $2 \times 10^5$ working report), breaking past the Sorenson–Webster 13-base Miller–Rabin
> barrier $\psi_{13} \approx 3.317 \times 10^{24}$ ($X \approx 1.49 \times 10^8$) via an
> **exact algebraic Pocklington primality proof** for every cofactor $c \ge \psi_{13}$.

## Main results

* **Range certified:** every integer $1 \le n \le \text{<!-- const:X_MAX -->200000000<!-- /const -->}$ (200 contiguous blocks of $10^6$).
* **Exact divisor sum:** $T(2 \times 10^8) = \text{<!-- const:T_XMAX -->5931158954<!-- /const -->}$.
* **Asymptotic diagnostics ($R \approx 0.50739588$, $3R \approx 1.52218764$):**
  * $T(2 \times 10^8) / (X \log X) = \text{<!-- const:RATIO_XMAX -->1.551536<!-- /const -->}$
  * $T(2 \times 10^8) / X - 3R \log X = \text{<!-- const:RESID_XMAX -->0.560962<!-- /const -->}$
* **Largest divisor count:** $\tau(n^3 + 2) = \text{<!-- const:MAX_TAU -->12288<!-- /const -->}$ attained at $n = \text{<!-- const:MAX_N -->123205372<!-- /const -->}$.
* **Unconditional algebraic Pocklington proofs above $\psi_{13}$:** `<!-- const:POCK_PROVED -->1436665<!-- /const -->` large prime cofactors $c \ge 3.317 \times 10^{24}$ proved prime unconditionally; `<!-- const:SEMI_CNT -->26756741<!-- /const -->` semiprime cofactors proved composite by witness; zero square cofactors.
* **Exact baseline reproduction:** 100% exact match on all 13 rows of `jartox11` (`hn6h5c`) and the erdosproblemaday.com working report ($10^2$ through $10^8$: $T(10^8) = 2{,}860{,}096{,}088$).

## Breaking the $\psi_{13}$ barrier unconditionally & dual independent verification

After dividing out every prime $p \le X = 2 \times 10^8$ from $n^3 + 2$, the remaining cofactor
$c \le 8 \times 10^{24} + 2 < (X + 1)^3$ has at most two prime factors. Whenever any prime
$p \ge 3$ divides $n^3 + 2$, $c \le (8/3) \times 10^{24} < \psi_{13} = 3{,}317{,}044{,}064{,}679{,}887{,}385{,}961{,}981$,
where 13-base Miller–Rabin is unconditionally deterministic (Sorenson & Webster 2017). Hence
$c \ge \psi_{13}$ can **only** occur in two algebraic cases:

1. $c = n^3 + 2$, where $c - 1 = n^3 + 1 = (n + 1)(n^2 - n + 1)$ factors completely via 64-bit arithmetic;
2. $c = (n^3 + 2)/2$ ($n = 2m$), where $c - 1 = 4m^3$ factors completely via $m \le 10^8$.

In both cases, the complete prime factorization of $c - 1$ yields a 100% unconditional
Pocklington primality proof for every prime cofactor $c \ge \psi_{13}$ — zero conjectures!

Two architecturally independent C11 engines agreed **bit-for-bit across all 200 blocks** (dual
64-bit hash `<!-- const:HASH_AB -->afc17ff4e188369f<!-- /const -->`):

1. **Implementation A (`tau_975_a.c`):** Adleman–Manders–Miller cubic roots mod $p$, 2-limb CIOS
   128-bit Montgomery Miller–Rabin & Pocklington, 1,000,000-element blocks, odd bit-packed sieve.
2. **Implementation B (`tau_975_b.c`):** Cantor–Zassenhaus polynomial splitting of $x^3 + 2$ in
   $\mathbb{F}_p[x]/(x^3 + 2)$, radix-$2^{32}$ non-Montgomery 128-bit `mulmod128_r32`, 500,000-element
   half-blocks, byte sieve.
3. **Pure-Python `verify.py` (< 2 s, stdlib only):** verifies SHA-256 digests, bit-exact A/B
   agreement across all 200 blocks, cumulative conservation & global hash, all 13 baseline rows,
   direct pure-Python exact factorization of $T(10^3) = 11{,}056$ and the `max_tau` witness, and
   a 6-case planted-fault `--self-test`.

### Artifact SHA-256 digest

* `results/blocks_a.tsv`: `<!-- const:BLOCKS_A_SHA256 -->6067e51d3952623e918fcb6afafa0c11819c5ca5bfe660664cf2c1055e511e15<!-- /const -->`

## Verify

Python 3.9+ standard library only (< 2 s):

```sh
./verify.sh                     # full verification + 6-case planted-fault self-test
python3 verify.py               # digests, A/B agreement, conservation, baselines, witnesses
python3 verify.py --self-test   # 6 planted faults rejected (exit 10 + VIOLATION:), control CONTROL_OK
```

## Prior work and credits

* `jartox11` (erdosproblemaday.com `hn6h5c`, 2026-12-22, `jartox11/erdos-mining` problem 975):
  exact $T(X)$ through $X = 10^8$ ($2{,}860{,}096{,}088$), constant $R = 0.50739588 \pm 10^{-8}$,
  and second-term heuristic $2C_0 - 3R \approx 0.5605$.
* erdosproblemaday.com working report `/report/975` (July 2026): exact table through $2 \times 10^5$
  and $d \le X$ reduction $2R X \log X$.
* Sorenson & Webster (Math. Comp. 86, 2017): deterministic 13-base strong probable prime bound $\psi_{13}$.

## Licence

MIT (see `LICENCE`).
