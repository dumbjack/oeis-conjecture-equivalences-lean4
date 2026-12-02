# Exact Lean 4 Equivalences for Two Open OEIS Conjectures

This repository contains complete, zero-`sorry` Lean 4 (`v4.33.1` + Mathlib `v4.33.1`) formalizations of two exact logical equivalences linking open OEIS conjectures from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) to classical open problems in elementary number theory.

本仓库包含两个开放数论猜想精确等价定理的完整 Lean 4（`v4.33.1` + Mathlib `v4.33.1`）形式化证明（零 `sorry`、零自定义公理），将 [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) 中的两个 OEIS 开放猜想精确归约到了两个经典开放数论难题。

---

## Summary of Formalized Theorems / 形式化定理总览

### 1. OEIS A215926 Conjecture 1 $\iff$ Non-Power-of-2 Almost Perfect Numbers
- **File**: [`OeisEquivalences/A215926.lean`](OeisEquivalences/A215926.lean)
- **Source conjectures**:
  - [OEIS A215926](https://oeis.org/A215926) (`FormalConjectures/OEIS/215926.lean`): for $n \ge 2$, $a(n)$ is the smallest deficient integer $k$ such that $kn$ is non-deficient (perfect or abundant). Conjecture 1 asks whether $a(n) \in \{1, 3\} \cup \{2^r : r \ge 0\}$ for all $n \ge 2$.
  - [Almost Perfect Numbers](https://en.wikipedia.org/wiki/Almost_perfect_number) (`FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean`, [MathWorld](https://mathworld.wolfram.com/AlmostPerfectNumber.html)): does there exist an integer $k$ with $\sigma_1(k) = 2k - 1$ that is not a power of $2$?
- **Formalized results**:
  1. **`OeisA215926.a_even_mem` & `OeisA215926.conjecture_1_of_even`** *(unconditional)*:
     For every even $n \ge 2$, $a(n) \in \{1, 2, 3\}$. In particular, `OeisA215926.conjecture_1` holds unconditionally for all even $n \ge 2$.
  2. **`OeisA215926.conjecture_1_iff_no_nonpow2_almost_perfect`** *(exact equivalence)*:
     ```lean
     theorem conjecture_1_iff_no_nonpow2_almost_perfect :
         (∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo) ↔
         ¬ (∃ k : ℕ, AlmostPerfectNumbers.AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r)
     ```
- **Proof overview**:
  - *Even $n \ge 2$*: $6 \mid 3n$, so $3n$ is non-deficient and $3$ is deficient, yielding $1 \le a(n) \le 3$.
  - *Forward ($\Leftarrow$)*: For odd $n \ge 2$, if $k = a(n)$ is not a power of $2$, let $m = \lfloor \log_2 k \rfloor$ so $2^m < k < 2^{m+1}$. Minimality of $k$ makes $2^m n$ deficient, while $kn$ is non-deficient. Combining $\sigma_1(2^m n) = (2^{m+1} - 1)\sigma_1(n) < 2 \cdot 2^m n$ with $2kn \le \sigma_1(kn) \le \sigma_1(k)\sigma_1(n)$ forces $2k - 2 < \sigma_1(k) < 2k$, so $\sigma_1(k) = 2k - 1$ ($k$ is a non-power-of-$2$ almost perfect number).
  - *Converse ($\Rightarrow$)*: Let $k_0$ be the least non-power-of-$2$ almost perfect number and $m = \lfloor \log_2 k_0 \rfloor \ge 1$. Using the divergence of $\sum_{p} 1/p$ (`Nat.Primes.not_summable_one_div`), construct an odd squarefree $n \ge 2$ coprime to $k_0$ whose abundancy index $\sigma_1(n)/n$ lies in $\left[\frac{2k_0}{2k_0-1}, \frac{2 \cdot 2^m}{2 \cdot 2^m - 1}\right)$. Then $a(n) = k_0 \notin \{1, 3\} \cup \{2^r\}$.

### 2. OEIS A017666 Conjecture (Jaycob Coleman, 2014) $\iff$ Nonexistence of Odd Multiply Perfect Numbers
- **File**: [`OeisEquivalences/A017666.lean`](OeisEquivalences/A017666.lean)
- **Source conjectures**:
  - [OEIS A017666](https://oeis.org/A017666) (`FormalConjectures/OEIS/17666.lean`): for $n > 0$, $a(n) = n / \gcd(n, \sigma_1(n))$ is the denominator of $\sum_{d \mid n} 1/d = \sigma_1(n)/n$ in lowest terms. Jaycob Coleman (2014) conjectured that if $a(n)$ is a practical number ([OEIS A005153](https://oeis.org/A005153), `FormalConjectures/OEIS/5153.lean`), then $n$ is also practical.
  - [Multiply Perfect Numbers](https://oeis.org/A007691): whether any odd multiply perfect number $q > 1$ (i.e., $q \mid \sigma_1(q)$) exists is a classical open problem.
- **Formalized results**:
  1. **Stewart's (1954) characterization of practical numbers** (`not_isPractical_of_gap`, `isFullPractical_mul_prime_pow`, `exists_gap_factorization`).
  2. **`OeisA17666.conjecture_iff_no_odd_multiply_perfect`** *(exact equivalence)*:
     ```lean
     theorem conjecture_iff_no_odd_multiply_perfect :
         (∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n) ↔
         ¬ (∃ q : ℕ, 1 < q ∧ Odd q ∧ q ∣ σ 1 q)
     ```
- **Proof overview**:
  - *Converse ($\Rightarrow$)*: If $q > 1$ is odd and $q \mid \sigma_1(q)$, then $a(q) = 1$ is practical, whereas $q$ is not practical (since $2$ cannot be written as a sum of distinct odd divisors of $q$).
  - *Forward ($\Leftarrow$)*: If $n > 0$ is not practical, Stewart's characterization yields a coprime factorization $n = P Q$ with $Q > 1$ and every prime factor $p \mid Q$ satisfying $p > 1 + \sigma_1(P)$ (in particular $Q$ is odd). Factoring $a(n) = P' Q'$ with $P' \mid P$ and $Q' \mid Q$: if $Q' > 1$ then $a(n)$ fails Stewart's gap condition, contradicting practicality of $a(n)$. Hence $Q' = 1$, so $Q \mid \gcd(n, \sigma_1(n)) \mid \sigma_1(P)\sigma_1(Q)$. Since every prime factor of $Q$ exceeds $\sigma_1(P)$, $\gcd(Q, \sigma_1(P)) = 1$, giving $Q \mid \sigma_1(Q)$.

---

## Verification & Axiom Audit / 验证与公理审计

All definitions match `google-deepmind/formal-conjectures` verbatim. Verified with Lean `v4.33.1` and Mathlib `v4.33.1`:

```bash
lake exe cache get
lake build
```

`#print axioms` confirms all four main theorems depend **only** on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with **0 `sorry`**, **0 custom axioms**, and **0 warnings**:

- `OeisA215926.a_even_mem`: `[propext, Classical.choice, Quot.sound]`
- `OeisA215926.conjecture_1_of_even`: `[propext, Classical.choice, Quot.sound]`
- `OeisA215926.conjecture_1_iff_no_nonpow2_almost_perfect`: `[propext, Classical.choice, Quot.sound]`
- `OeisA17666.conjecture_iff_no_odd_multiply_perfect`: `[propext, Classical.choice, Quot.sound]`
