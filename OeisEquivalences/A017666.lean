import Mathlib

/-!
# Exact Equivalence between OEIS A017666 Conjecture and Nonexistence of Odd Multiply Perfect Numbers

This file formalizes the exact logical equivalence for Jaycob Coleman's 2014 conjecture
(`FormalConjectures/OEIS/17666.lean` in `google-deepmind/formal-conjectures`):

* For $n > 0$, let $a(n) = n / \gcd(n, \sigma_1(n))$ be the denominator of
  $\sum_{d \mid n} 1/d = \sigma_1(n) / n$ in lowest terms (OEIS A017666).
* A positive integer $n$ is *practical* (OEIS A005153) if every $m \le n$ is a sum of distinct
  divisors of $n$.
* **Main Theorem (`OeisA17666.conjecture_iff_no_odd_multiply_perfect`)**:
  $(\forall n > 0,\ \text{Practical}(a(n)) \to \text{Practical}(n))$ holds **if and only if**
  there is no odd multiply perfect number $q > 1$ (i.e., $q > 1$, $\text{Odd } q$, and
  $q \mid \sigma_1(q)$).

Along the way, we formalize Stewart's (1954) structural characterization of practical numbers.
-/

open Nat
open scoped ArithmeticFunction.sigma BigOperators

/-- The set of subset sums of a set `A ⊆ ℕ` (verbatim from `FormalConjecturesForMathlib`). -/
def subsetSums (A : Set ℕ) : Set ℕ :=
  {n | ∃ B : Finset ℕ, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

namespace Nat

/-- A natural number $n$ is *practical* if every $m \le n$ can be represented as a sum of
distinct divisors of $n$ (verbatim from `FormalConjecturesForMathlib`). -/
def IsPractical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → m ∈ subsetSums n.divisors

end Nat

namespace OeisA5153

/-- A positive integer $n$ is practical (OEIS A005153). -/
def A (n : ℕ) : Prop :=
  0 < n ∧ Nat.IsPractical n

end OeisA5153

namespace OeisA17666

/-- Denominator of sum of reciprocals of divisors of $n$ (OEIS A017666). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1
  else n / Nat.gcd n (∑ d ∈ n.divisors, d)

/-! ### Helper lemmas on `σ 1` and Stewart's characterization of practical numbers -/

lemma sigma_one_eq_sum_divisors (n : ℕ) : σ 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

lemma le_sigma_one {n : ℕ} (hn : 0 < n) : n ≤ σ 1 n := by
  rw [sigma_one_eq_sum_divisors]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n (by omega))

lemma sigma_one_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n :=
  lt_of_lt_of_le hn (le_sigma_one hn)

lemma sigma_one_dvd_le {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : σ 1 a ≤ σ 1 b := by
  rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors]
  exact Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd (by omega) hab)

/-- Strong practical property: every `m ≤ σ 1 P` is a sum of distinct divisors of `P`. -/
def IsFullPractical (P : ℕ) : Prop :=
  0 < P ∧ ∀ m, m ≤ σ 1 P → m ∈ subsetSums P.divisors

lemma isFullPractical_one : IsFullPractical 1 := by
  refine ⟨by decide, fun m hm => ?_⟩
  have hsig : σ 1 1 = 1 := by decide
  rw [hsig] at hm
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma isFullPractical_imp_isPractical {P : ℕ} (hP : IsFullPractical P) : Nat.IsPractical P :=
  fun m hm => hP.2 m (hm.trans (le_sigma_one hP.1))

/-- **Stewart's Necessity (Gap Obstruction)**: If `n = P * Q` with `0 < P`, `1 < Q`, `Coprime P Q`,
    and every prime factor of `Q` exceeds `1 + σ 1 P`, then `n` is not practical. -/
lemma not_isPractical_of_gap {P Q : ℕ} (hP : 0 < P) (hQ : 1 < Q)
    (hgap : ∀ p : ℕ, p.Prime → p ∣ Q → 1 + σ 1 P < p) :
    ¬ Nat.IsPractical (P * Q) := by
  intro hprac
  set m := 1 + σ 1 P
  have hp_ex : ∃ p, p.Prime ∧ p ∣ Q := ⟨Q.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd Q⟩
  obtain ⟨p₀, hp₀, hp₀Q⟩ := hp_ex
  have hm_lt_p₀ : m < p₀ := hgap p₀ hp₀ hp₀Q
  have hp₀_le_Q : p₀ ≤ Q := Nat.le_of_dvd (by omega) hp₀Q
  have hm_le_PQ : m ≤ P * Q := by
    have : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hP
    omega
  obtain ⟨B, hB_sub, hm_eq⟩ := hprac m hm_le_PQ
  -- Every element d ∈ B must divide P.
  have hB_P : B ⊆ P.divisors := by
    intro d hd
    have hd_mem : d ∈ (P * Q).divisors := hB_sub hd
    have hd_dvd : d ∣ P * Q := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_le_m : d ≤ m := by
      rw [hm_eq]
      exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    have hd₁_pos : 0 < d₁ := Nat.pos_of_mul_pos_right hd_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_mul_pos_left hd_pos
    have hd₂_eq1 : d₂ = 1 := by
      by_contra hne1
      have hd₂_gt1 : 1 < d₂ := by omega
      have hq_prime : d₂.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd_Q : d₂.minFac ∣ Q := (Nat.minFac_dvd d₂).trans hd₂
      have hm_lt_q : m < d₂.minFac := hgap d₂.minFac hq_prime hq_dvd_Q
      have hq_le_d₂ : d₂.minFac ≤ d₂ := Nat.le_of_dvd hd₂_pos (Nat.minFac_dvd d₂)
      have hd₂_le_prod : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hd₁_pos
      omega
    rw [hd₂_eq1, mul_one]
    exact Nat.mem_divisors.mpr ⟨hd₁, by omega⟩
  have hsum_le : ∑ d ∈ B, d ≤ σ 1 P := by
    rw [sigma_one_eq_sum_divisors]
    exact Finset.sum_le_sum_of_subset hB_P
  omega

/-- **Stewart's Extension Step**: If `P` is full-practical, `p` is prime coprime to `P`,
    and `p ≤ 1 + σ 1 P`, then `P * p ^ e` is full-practical for every `e : ℕ`. -/
lemma isFullPractical_mul_prime_pow {P p : ℕ} (hP : IsFullPractical P) (hp : p.Prime)
    (hcop : Nat.Coprime P p) (hle : p ≤ 1 + σ 1 P) :
    ∀ e : ℕ, IsFullPractical (P * p ^ e) ∧ p ^ (e + 1) ≤ 1 + σ 1 (P * p ^ e) := by
  intro e
  induction e with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, pow_one]
    exact ⟨hP, hle⟩
  | succ k ih =>
    rcases ih with ⟨ih_fp, ih_bound⟩
    have hcop_k : Nat.Coprime P (p ^ k) := hcop.pow_right k
    have hcop_succ : Nat.Coprime P (p ^ (k + 1)) := hcop.pow_right (k + 1)
    have hsig_pow : σ 1 (p ^ (k + 1)) = σ 1 (p ^ k) + p ^ (k + 1) := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp]
      simp only [mul_one, Finset.sum_range_succ]
    have hsig_eq : σ 1 (P * p ^ (k + 1)) = σ 1 (P * p ^ k) + p ^ (k + 1) * σ 1 P := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_succ,
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_k, hsig_pow]
      ring
    have hpow_pos : 0 < p ^ (k + 1) := pow_pos hp.pos _
    have hnext_bound : p ^ (k + 2) ≤ 1 + σ 1 (P * p ^ (k + 1)) := by
      rw [hsig_eq]
      have h1 : p ^ (k + 2) = p * p ^ (k + 1) := by ring
      have h2 : p * p ^ (k + 1) ≤ (1 + σ 1 P) * p ^ (k + 1) := Nat.mul_le_mul_right _ hle
      nlinarith
    refine ⟨⟨Nat.mul_pos hP.1 hpow_pos, fun m hm => ?_⟩, hnext_bound⟩
    -- Decompose m = r + q * p^(k+1) with q ≤ σ 1 P and r ≤ σ 1 (P * p^k).
    set q := min (m / p ^ (k + 1)) (σ 1 P)
    set r := m - q * p ^ (k + 1)
    have hq_le : q ≤ σ 1 P := min_le_right _ _
    have hq_mul_le : q * p ^ (k + 1) ≤ m := by
      have : q ≤ m / p ^ (k + 1) := min_le_left _ _
      calc q * p ^ (k + 1) ≤ (m / p ^ (k + 1)) * p ^ (k + 1) := Nat.mul_le_mul_right _ this
        _ ≤ m := Nat.div_mul_le_self m _
    have hm_decomp : m = r + q * p ^ (k + 1) := by omega
    have hr_le : r ≤ σ 1 (P * p ^ k) := by
      by_cases hcmp : m / p ^ (k + 1) ≤ σ 1 P
      · have hq_eq : q = m / p ^ (k + 1) := min_eq_left hcmp
        have hr_lt : r < p ^ (k + 1) := by
          have hdiv := Nat.div_add_mod m (p ^ (k + 1))
          have hmod := Nat.mod_lt m hpow_pos
          have : q * p ^ (k + 1) = p ^ (k + 1) * (m / p ^ (k + 1)) := by rw [hq_eq, mul_comm]
          omega
        omega
      · have hq_eq : q = σ 1 P := min_eq_right (by omega)
        rw [hsig_eq] at hm
        have : q * p ^ (k + 1) = p ^ (k + 1) * σ 1 P := by rw [hq_eq, mul_comm]
        omega
    obtain ⟨C, hC_sub, hq_sum⟩ := hP.2 q hq_le
    obtain ⟨D, hD_sub, hr_sum⟩ := ih_fp.2 r hr_le
    set C' : Finset ℕ := C.image (fun d => d * p ^ (k + 1))
    -- D and C' are disjoint because elements of C' are divisible by p^(k+1), while elements of D are not.
    have hdisj : Disjoint D C' := by
      rw [Finset.disjoint_left]
      intro x hxD hxC'
      rcases Finset.mem_image.mp hxC' with ⟨d, _, rfl⟩
      have hx_dvd : d * p ^ (k + 1) ∣ P * p ^ k := (Nat.mem_divisors.mp (hD_sub hxD)).1
      have hpow_dvd : p ^ (k + 1) ∣ P * p ^ k := (dvd_mul_left _ _).trans hx_dvd
      have hpow_dvd' : p ^ k * p ∣ p ^ k * P := by
        simpa [pow_succ, mul_comm] using hpow_dvd
      have hp_dvd_P : p ∣ P := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp hpow_dvd'
      have hp_dvd_gcd : p ∣ Nat.gcd P p := Nat.dvd_gcd hp_dvd_P (dvd_refl p)
      rw [hcop.gcd_eq_one] at hp_dvd_gcd
      exact hp.not_dvd_one hp_dvd_gcd
    refine ⟨D ∪ C', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxD | hxC'
      · have hdvd : x ∣ P * p ^ k := (Nat.mem_divisors.mp (hD_sub hxD)).1
        have hmul : P * p ^ k ∣ P * p ^ (k + 1) :=
          Nat.mul_dvd_mul_left P (Nat.pow_dvd_pow p (Nat.le_succ k))
        exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hdvd.trans hmul, (Nat.mul_pos hP.1 hpow_pos).ne'⟩)
      · rcases Finset.mem_image.mp hxC' with ⟨d, hdC, rfl⟩
        have hd_dvd : d ∣ P := (Nat.mem_divisors.mp (hC_sub hdC)).1
        exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_right hd_dvd (p ^ (k + 1)), (Nat.mul_pos hP.1 hpow_pos).ne'⟩)
    · rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (fun d => d * p ^ (k + 1)) (C : Set ℕ) := by
        intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_right hpow_pos hxy
      have hC'_sum : ∑ x ∈ C', x = q * p ^ (k + 1) := by
        dsimp only [C']
        rw [Finset.sum_image (f := fun x => x) hinj, hq_sum, Finset.sum_mul]
      rw [hC'_sum, ← hr_sum, hm_decomp]

/-- Every non-practical positive integer `n` admits a coprime factorization `n = P * Q`
    with `0 < P`, `1 < Q`, and every prime factor of `Q` strictly exceeding `1 + σ 1 P`. -/
lemma exists_gap_factorization_aux :
    ∀ Q : ℕ, ∀ P : ℕ, 0 < Q → IsFullPractical P → Nat.Coprime P Q →
      ¬ Nat.IsPractical (P * Q) →
      ∃ P' Q' : ℕ, P * Q = P' * Q' ∧ 0 < P' ∧ 1 < Q' ∧ Nat.Coprime P' Q' ∧
        ∀ p : ℕ, p.Prime → p ∣ Q' → 1 + σ 1 P' < p := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hP hcop hnotprac
    by_cases hQ1 : Q = 1
    · subst hQ1
      rw [mul_one] at hnotprac
      exact absurd (isFullPractical_imp_isPractical hP) hnotprac
    · have hQ_gt1 : 1 < Q := by omega
      set p := Q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpQ : p ∣ Q := Nat.minFac_dvd Q
      by_cases hgap : 1 + σ 1 P < p
      · refine ⟨P, Q, rfl, hP.1, hQ_gt1, hcop, fun r hr hrQ => ?_⟩
        have hple : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrQ
        omega
      · push Not at hgap
        set e := Q.factorization p
        have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hpQ
        have hpe_dvd : p ^ e ∣ Q := Nat.ordProj_dvd Q p
        set Q' := Q / p ^ e
        have hQ_eq : Q = p ^ e * Q' := (Nat.mul_div_cancel' hpe_dvd).symm
        have hQ'_pos : 0 < Q' := Nat.pos_of_mul_pos_left (hQ_eq ▸ hQ)
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hQ'_lt : Q' < Q := by
          rw [hQ_eq]
          exact lt_mul_of_one_lt_left hQ'_pos hpe_gt1
        have hp_not_dvd_Q' : ¬ p ∣ Q' := by
          intro hdiv
          have hpow1 : p ^ (e + 1) ∣ Q := by
            rw [hQ_eq, pow_succ]
            exact Nat.mul_dvd_mul_left (p ^ e) hdiv
          have hle_e : e + 1 ≤ Q.factorization p :=
            (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow1
          omega
        have hcop_P_p : Nat.Coprime P p := hcop.coprime_dvd_right hpQ
        have hcop_P_Q' : Nat.Coprime P Q' := hcop.coprime_dvd_right (by rw [hQ_eq]; exact dvd_mul_left _ _)
        have hcop_p_Q' : Nat.Coprime p Q' := hp.coprime_iff_not_dvd.mpr hp_not_dvd_Q'
        have hcop_next : Nat.Coprime (P * p ^ e) Q' := hcop_P_Q'.mul_left (hcop_p_Q'.pow_left e)
        have hfp_next : IsFullPractical (P * p ^ e) :=
          (isFullPractical_mul_prime_pow hP hp hcop_P_p hgap e).1
        have heq_mul : P * Q = (P * p ^ e) * Q' := by rw [hQ_eq]; ring
        rw [heq_mul] at hnotprac ⊢
        exact ih Q' hQ'_lt (P * p ^ e) hQ'_pos hfp_next hcop_next hnotprac

lemma exists_gap_factorization {n : ℕ} (hn : 0 < n) (hnotprac : ¬ Nat.IsPractical n) :
    ∃ P Q : ℕ, n = P * Q ∧ 0 < P ∧ 1 < Q ∧ Nat.Coprime P Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → 1 + σ 1 P < p := by
  have h := exists_gap_factorization_aux n 1 hn isFullPractical_one (Nat.coprime_one_left n)
    (by simpa using hnotprac)
  simpa using h

/-! ### Main Equivalence Theorem -/

/-- Forward direction: If no odd multiply perfect number exists, then `OeisA17666.conjecture` holds. -/
theorem conjecture_of_no_odd_multiply_perfect
    (hno : ¬ ∃ q : ℕ, 1 < q ∧ Odd q ∧ q ∣ σ 1 q) :
    ∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n := by
  intro n hn ha_prac
  refine ⟨hn, ?_⟩
  by_contra hnotprac
  obtain ⟨P, Q, hn_eq, hP, hQ, hcopPQ, hgap⟩ := exists_gap_factorization hn hnotprac
  -- Q is odd, because 1 + σ 1 P ≥ 2 prevents 2 ∣ Q.
  have hQ_odd : Odd Q := by
    rw [Nat.odd_iff]
    have hnot2 : ¬ 2 ∣ Q := by
      intro h2
      have := hgap 2 Nat.prime_two h2
      have := sigma_one_pos hP
      omega
    omega
  -- Express a n = P' * Q' with P' ∣ P and Q' ∣ Q.
  set g := Nat.gcd n (∑ d ∈ n.divisors, d)
  have ha_eq : a n = n / g := by
    unfold a
    simp [show n ≠ 0 by omega, g]
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n _
  have hg_dvd_sig : g ∣ σ 1 n := by
    rw [sigma_one_eq_sum_divisors]
    exact Nat.gcd_dvd_right n _
  have ha_mul_g : a n * g = n := by
    rw [ha_eq]
    exact Nat.div_mul_cancel hg_dvd_n
  have ha_dvd_n : a n ∣ P * Q := ⟨g, by rw [← hn_eq, ha_mul_g]⟩
  obtain ⟨P', Q', hP'_dvd, hQ'_dvd, ha_decomp⟩ := Nat.dvd_mul.mp ha_dvd_n
  have hP'_pos : 0 < P' := Nat.pos_of_mul_pos_right (ha_decomp ▸ ha_prac.1)
  have hQ'_pos : 0 < Q' := Nat.pos_of_mul_pos_left (ha_decomp ▸ ha_prac.1)
  -- If Q' > 1, then a n = P' * Q' is not practical, contradicting ha_prac.
  have hQ'_eq1 : Q' = 1 := by
    by_contra hne1
    have hQ'_gt1 : 1 < Q' := by omega
    have hgap' : ∀ p : ℕ, p.Prime → p ∣ Q' → 1 + σ 1 P' < p := by
      intro p hp hpQ'
      have h1 : 1 + σ 1 P < p := hgap p hp (hpQ'.trans hQ'_dvd)
      have h2 : σ 1 P' ≤ σ 1 P := sigma_one_dvd_le hP'_dvd hP
      omega
    have hnot : ¬ Nat.IsPractical (P' * Q') := not_isPractical_of_gap hP'_pos hQ'_gt1 hgap'
    rw [ha_decomp] at hnot
    exact hnot ha_prac.2
  -- Hence Coprime Q (a n), so Q ∣ g ∣ σ 1 n = σ 1 P * σ 1 Q.
  have hcop_aQ : Nat.Coprime Q (a n) := by
    rw [← ha_decomp, hQ'_eq1, mul_one]
    exact hcopPQ.symm.coprime_dvd_right hP'_dvd
  have hQ_dvd_g : Q ∣ g := by
    have hQ_dvd_mul : Q ∣ a n * g := by rw [ha_mul_g, hn_eq]; exact dvd_mul_left Q P
    exact hcop_aQ.dvd_of_dvd_mul_left hQ_dvd_mul
  have hQ_dvd_sigPQ : Q ∣ σ 1 P * σ 1 Q := by
    have h1 : Q ∣ σ 1 n := hQ_dvd_g.trans hg_dvd_sig
    rw [hn_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcopPQ] at h1
    exact h1
  -- Since every prime factor of Q is > 1 + σ 1 P > σ 1 P, Coprime Q (σ 1 P).
  have hcop_Q_sigP : Nat.Coprime Q (σ 1 P) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set p := (Nat.gcd Q (σ 1 P)).minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpQ : p ∣ Q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpSig : p ∣ σ 1 P := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hgt : 1 + σ 1 P < p := hgap p hp hpQ
    have hle : p ≤ σ 1 P := Nat.le_of_dvd (sigma_one_pos hP) hpSig
    omega
  have hQ_dvd_sigQ : Q ∣ σ 1 Q := hcop_Q_sigP.dvd_of_dvd_mul_left hQ_dvd_sigPQ
  exact hno ⟨Q, hQ, hQ_odd, hQ_dvd_sigQ⟩

/-- Converse direction: `OeisA17666.conjecture` implies no odd multiply perfect number exists. -/
theorem no_odd_multiply_perfect_of_conjecture
    (hconj : ∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n) :
    ¬ ∃ q : ℕ, 1 < q ∧ Odd q ∧ q ∣ σ 1 q := by
  rintro ⟨q, hq1, hq_odd, hq_dvd⟩
  have hq_pos : 0 < q := by omega
  have ha_eq1 : a q = 1 := by
    unfold a
    rw [if_neg (by omega : q ≠ 0)]
    have hdvd : q ∣ ∑ d ∈ q.divisors, d := by
      rw [← sigma_one_eq_sum_divisors]
      exact hq_dvd
    rw [Nat.gcd_eq_left hdvd, Nat.div_self hq_pos]
  have ha_prac : OeisA5153.A (a q) := by
    rw [ha_eq1]
    exact ⟨by decide, isFullPractical_imp_isPractical isFullPractical_one⟩
  have hq_prac : OeisA5153.A q := hconj q hq_pos ha_prac
  -- 2 ≤ q cannot be a sum of distinct divisors of an odd number q.
  obtain ⟨B, hB_sub, hsum2⟩ := hq_prac.2 2 (by omega)
  have hB_sub1 : B ⊆ {1} := by
    intro d hd
    have hd_mem : d ∈ q.divisors := hB_sub hd
    have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hd_le2 : d ≤ 2 := by
      rw [hsum2]
      exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    have hd_ne2 : d ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨k, hk⟩ := hq_odd
      obtain ⟨m, hm⟩ := hd_dvd
      omega
    exact Finset.mem_singleton.mpr (by omega)
  have hle1 : ∑ d ∈ B, d ≤ 1 := by
    calc ∑ d ∈ B, d ≤ ∑ d ∈ ({1} : Finset ℕ), d := Finset.sum_le_sum_of_subset hB_sub1
      _ = 1 := by simp
  omega

/-- **Main Theorem 2**: Jaycob Coleman's conjecture on OEIS A017666 holds if and only if
    there is no odd multiply perfect number. -/
theorem conjecture_iff_no_odd_multiply_perfect :
    (∀ n : ℕ, 0 < n → OeisA5153.A (a n) → OeisA5153.A n) ↔
    ¬ (∃ q : ℕ, 1 < q ∧ Odd q ∧ q ∣ σ 1 q) :=
  ⟨no_odd_multiply_perfect_of_conjecture, conjecture_of_no_odd_multiply_perfect⟩

end OeisA17666
