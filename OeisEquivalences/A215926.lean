import Mathlib

/-!
# Exact Equivalence between OEIS A215926 Conjecture 1 and Non-Power-of-2 Almost Perfect Numbers

This file formalizes two results relating `FormalConjectures/OEIS/215926.lean` and
`FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean` from `google-deepmind/formal-conjectures`:

1. **Unconditional even case (`OeisA215926.a_even_mem`)**: For every even $n \ge 2$,
   $a(n) \in \{1, 2, 3\}$, so `OeisA215926.conjecture_1` holds unconditionally for all even $n \ge 2$.
2. **Exact equivalence (`OeisA215926.conjecture_1_iff_no_nonpow2_almost_perfect`)**:
   `OeisA215926.conjecture_1` holds for all $n \ge 2$ **if and only if** there is no
   almost perfect number ($\sigma_1(n) = 2n - 1$) that is not a power of $2$.
-/

open Nat
open scoped ArithmeticFunction.sigma BigOperators

namespace AlmostPerfectNumbers

/-- A number is almost perfect if the sum of its divisors is equal to $2n - 1$. -/
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

end AlmostPerfectNumbers

namespace OeisA215926

/-- Smallest deficient number $k$ such that $k \cdot n$ is non-deficient (perfect or abundant). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}

/-! ### Basic arithmetic lemmas for `σ 1` and deficiency -/

lemma sigma_one_eq_sum_divisors (n : ℕ) : σ 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

lemma sigma_one_eq_properDivisors_add (n : ℕ) :
    σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [sigma_one_eq_sum_divisors, ← Nat.sum_divisors_eq_sum_properDivisors_add_self]

lemma deficient_iff_sigma {n : ℕ} : n.Deficient ↔ 0 < n ∧ σ 1 n < 2 * n := by
  unfold Nat.Deficient
  rw [sigma_one_eq_properDivisors_add]
  constructor
  · intro h
    refine ⟨?_, by omega⟩
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at h
  · rintro ⟨_, hsig⟩
    omega

lemma nonDeficient_iff_sigma {n : ℕ} : (n.Perfect ∨ n.Abundant) ↔ 0 < n ∧ 2 * n ≤ σ 1 n := by
  unfold Nat.Perfect Nat.Abundant
  rw [sigma_one_eq_properDivisors_add]
  constructor
  · rintro (⟨hsum, hpos⟩ | hsum)
    · exact ⟨hpos, by omega⟩
    · have hpos : 0 < n := by
        by_contra h
        have h0 : n = 0 := by omega
        subst h0
        simp at hsum
      exact ⟨hpos, by omega⟩
  · rintro ⟨hpos, hsig⟩
    rcases eq_or_lt_of_le (show n ≤ ∑ d ∈ n.properDivisors, d by omega) with heq | hlt
    · exact Or.inl ⟨heq.symm, hpos⟩
    · exact Or.inr hlt

lemma sigma_one_mul_le (m n : ℕ) : σ 1 (m * n) ≤ σ 1 m * σ 1 n := by
  rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have hsub : (m * n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdvd : d ∣ m * n := (Nat.mem_divisors.mp hd).1
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hm⟩, Nat.mem_divisors.mpr ⟨hb, hn⟩⟩, rfl⟩
  calc ∑ d ∈ (m * n).divisors, d
      ≤ ∑ d ∈ (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2), d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ m.divisors ×ˢ n.divisors, p.1 * p.2 :=
        Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (∑ a ∈ m.divisors, a) * (∑ b ∈ n.divisors, b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        congr 1
        ext a
        rw [Finset.mul_sum]

lemma sigma_one_two_pow (m : ℕ) : σ 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  simp only [mul_one]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

lemma two_pow_deficient (m : ℕ) : (2 ^ m).Deficient := by
  rw [deficient_iff_sigma, sigma_one_two_pow]
  refine ⟨Nat.pow_pos (by decide), ?_⟩
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  omega

lemma sigma_one_ge_add_one {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ σ 1 n := by
  rw [sigma_one_eq_sum_divisors]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self x (by omega)
  have hsum : ∑ d ∈ ({1, n} : Finset ℕ), d = 1 + n := Finset.sum_pair (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  omega

lemma sigma_one_mul_ge_mul_sigma_one {a b : ℕ} (hb : 0 < b) :
    b * σ 1 a ≤ σ 1 (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors]
  have hsub : a.divisors.image (fun d => d * b) ⊆ (a * b).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 b, by positivity⟩
  have hinj : Set.InjOn (fun d => d * b) (a.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hb hxy
  calc b * ∑ d ∈ a.divisors, d
      = ∑ d ∈ a.divisors, d * b := by
        rw [Finset.mul_sum]
        congr 1; ext d; ring
    _ = ∑ x ∈ a.divisors.image (fun d => d * b), x := (Finset.sum_image (f := id) hinj).symm
    _ ≤ ∑ d ∈ (a * b).divisors, d := Finset.sum_le_sum_of_subset hsub

lemma six_mul_nonDeficient {m : ℕ} (hm : 0 < m) : (6 * m).Perfect ∨ (6 * m).Abundant := by
  rw [nonDeficient_iff_sigma]
  refine ⟨by positivity, ?_⟩
  have h6 : σ 1 6 = 12 := by decide
  have hle := sigma_one_mul_ge_mul_sigma_one (a := 6) (b := m) hm
  rw [h6] at hle
  omega

/-! ### Nonemptiness of the candidate set for `a n` -/

lemma candidate_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}.Nonempty := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · refine ⟨3, by decide, ?_⟩
    have hm : 0 < m := by omega
    have h : 3 * (m + m) = 6 * m := by ring
    rw [h]
    exact six_mul_nonDeficient hm
  · set m := Nat.log 2 n + 1
    refine ⟨2 ^ m, two_pow_deficient m, ?_⟩
    rw [nonDeficient_iff_sigma]
    refine ⟨by positivity, ?_⟩
    have hcop : Nat.Coprime (2 ^ m) n :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        obtain ⟨r, hr⟩ := hodd
        omega)).pow_left m
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow]
    have hsig : n + 1 ≤ σ 1 n := sigma_one_ge_add_one hn
    have hpow : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) n
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h3 : (2 ^ (m + 1) - 1) * (n + 1) ≤ (2 ^ (m + 1) - 1) * σ 1 n :=
      Nat.mul_le_mul_left _ hsig
    have h4 : 2 * (2 ^ m * n) ≤ (2 ^ (m + 1) - 1) * (n + 1) := by
      zify [h1]
      nlinarith
    exact h4.trans h3

/-! ### Part 1: Unconditional proof for all even `n ≥ 2` -/

/-- For every even $n \ge 2$, $a(n) \in \{1, 2, 3\}$. -/
theorem a_even_mem (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    a n = 1 ∨ a n = 2 ∨ a n = 3 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  have hmem3 : 3 ∈ {k : ℕ | k.Deficient ∧ ((k * (m + m)).Perfect ∨ (k * (m + m)).Abundant)} := by
    refine ⟨by decide, ?_⟩
    have h : 3 * (m + m) = 6 * m := by ring
    rw [h]
    exact six_mul_nonDeficient hm
  have hle3 : a (m + m) ≤ 3 := Nat.sInf_le hmem3
  have hmem_a : a (m + m) ∈ {k : ℕ | k.Deficient ∧ ((k * (m + m)).Perfect ∨ (k * (m + m)).Abundant)} :=
    Nat.sInf_mem ⟨3, hmem3⟩
  have hpos : 0 < a (m + m) := (deficient_iff_sigma.mp hmem_a.1).1
  omega

/-- `OeisA215926.conjecture_1` holds unconditionally for all even $n \ge 2$. -/
theorem conjecture_1_of_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo := by
  rcases a_even_mem n hn heven with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inr (by rw [h2]; exact ⟨1, by norm_num⟩))
  · exact Or.inr (Or.inl h3)

/-! ### Part 2: Forward direction (`¬ ∃ non-pow2 almost perfect → conjecture_1`) -/

theorem conjecture_1_of_no_nonpow2_almost_perfect
    (hno : ¬ ∃ k : ℕ, AlmostPerfectNumbers.AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r) :
    ∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo := by
  intro n hn
  rcases Nat.even_or_odd n with heven | hodd
  · exact conjecture_1_of_even n hn heven
  · by_contra hcon
    push Not at hcon
    rcases hcon with ⟨hne1, hne3, hnotpow⟩
    set k := a n with hk_def
    have hne : {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)}.Nonempty :=
      candidate_nonempty hn
    have hk_mem : k ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} :=
      Nat.sInf_mem hne
    have hk_defic : k.Deficient := hk_mem.1
    have hk_pos : 0 < k := (deficient_iff_sigma.mp hk_defic).1
    have hk_sig_lt : σ 1 k < 2 * k := (deficient_iff_sigma.mp hk_defic).2
    have hkn_nondef : 2 * (k * n) ≤ σ 1 (k * n) := (nonDeficient_iff_sigma.mp hk_mem.2).2
    set m := Nat.log 2 k
    have hpow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : 2 ^ m < k := by
      rcases eq_or_lt_of_le hpow_le with heq | hlt
      · exfalso; exact hnotpow ⟨m, heq.symm⟩
      · exact hlt
    have hk_lt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    -- Since 2^m < k and 2^m is deficient, 2^m * n must be deficient.
    have h2mn_not : ¬ ((2 ^ m * n).Perfect ∨ (2 ^ m * n).Abundant) := by
      intro hnd
      have hmem2m : 2 ^ m ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} :=
        ⟨two_pow_deficient m, hnd⟩
      have hle : k ≤ 2 ^ m := Nat.sInf_le hmem2m
      omega
    have h2mn_sig_lt : σ 1 (2 ^ m * n) < 2 * (2 ^ m * n) := by
      by_contra hge
      push Not at hge
      exact h2mn_not (nonDeficient_iff_sigma.mpr ⟨by positivity, hge⟩)
    have hcop : Nat.Coprime (2 ^ m) n :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        obtain ⟨r, hr⟩ := hodd
        omega)).pow_left m
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_two_pow] at h2mn_sig_lt
    have hkn_le : 2 * (k * n) ≤ σ 1 k * σ 1 n := hkn_nondef.trans (sigma_one_mul_le k n)
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hmul : (2 ^ (m + 1) - 1) * (2 * (k * n)) < 2 * (2 ^ m * n) * σ 1 k := by
      calc (2 ^ (m + 1) - 1) * (2 * (k * n))
          ≤ (2 ^ (m + 1) - 1) * (σ 1 k * σ 1 n) := Nat.mul_le_mul_left _ hkn_le
        _ = ((2 ^ (m + 1) - 1) * σ 1 n) * σ 1 k := by ring
        _ < (2 * (2 ^ m * n)) * σ 1 k := by
            have hsig_k_pos : 0 < σ 1 k := by
              rw [sigma_one_eq_sum_divisors]
              exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
                ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
            exact Nat.mul_lt_mul_of_pos_right h2mn_sig_lt hsig_k_pos
    have hcancel : (2 ^ (m + 1) - 1) * k < 2 ^ m * σ 1 k := by
      have hmul' : 2 * n * ((2 ^ (m + 1) - 1) * k) < 2 * n * (2 ^ m * σ 1 k) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left hmul'
    have halmost : AlmostPerfectNumbers.AlmostPerfect k := by
      unfold AlmostPerfectNumbers.AlmostPerfect
      have hstep : 2 ^ m * (2 * k - 2) < 2 ^ m * σ 1 k := by
        zify [h1, (show 2 ≤ 2 * k by omega)] at hcancel ⊢
        nlinarith
      have hgt : 2 * k - 2 < σ 1 k := Nat.lt_of_mul_lt_mul_left hstep
      omega
    exact hno ⟨k, halmost, hnotpow⟩

/-! ### Part 3: Prime-product density lemma and converse direction -/

/-- For any finite set `S` of primes, the product of `1 + 1/p` equals `σ 1 (∏ p ∈ S, p) / (∏ p ∈ S, p)`. -/
lemma sigma_div_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (σ 1 (∏ p ∈ S, p) : ℚ) / (∏ p ∈ S, p : ℕ) = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime := hT_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hsig_q : σ 1 q = q + 1 := by
      simpa using ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hq_prime
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq_prime.pos
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hT_prime, hsig_q]
    congr 1
    field_simp
    push_cast
    ring

/-- The product of `1 + f i` (for `f i ≥ 0`) is at least `1 + ∑ f i`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    1 + ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 + f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a T)
    have hT0 : ∀ i ∈ T, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg hT0
    have hih := ih hT0
    nlinarith

/-- For any bound `B : ℕ` and target `M : ℚ`, there is a finite set `S` of primes all `> B`
    such that `∑ p ∈ S, (1 / p : ℚ) ≥ M`. -/
lemma exists_finset_primes_gt_sum_ge (B : ℕ) (M : ℚ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ B < p) ∧ M ≤ ∑ p ∈ S, (1 / (p : ℚ)) := by
  classical
  have hns : ¬ Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) :=
    Nat.Primes.not_summable_one_div
  set target : ℝ := (max M 0 : ℚ) + (B + 1 : ℕ) + 1
  have hunb : ∃ F : Finset Nat.Primes, target ≤ ∑ p ∈ F, ((1 : ℝ) / (p : ℕ)) := by
    by_contra hall
    push Not at hall
    exact hns (summable_of_sum_le (fun p => by positivity) (fun F => (hall F).le))
  obtain ⟨F, hF⟩ := hunb
  set S_all : Finset ℕ := F.image Subtype.val
  have hS_all_sum : ∑ p ∈ F, ((1 : ℝ) / (p : ℕ)) = ∑ p ∈ S_all, ((1 : ℝ) / (p : ℕ)) := by
    symm
    exact Finset.sum_image (f := fun p : ℕ => (1 : ℝ) / (p : ℕ))
      (fun x _ y _ hxy => Subtype.ext hxy)
  set S_gt : Finset ℕ := S_all.filter (fun p => B < p)
  set S_le : Finset ℕ := S_all.filter (fun p => ¬ (B < p))
  have hsplit : ∑ p ∈ S_all, ((1 : ℝ) / (p : ℕ)) =
      ∑ p ∈ S_gt, ((1 : ℝ) / (p : ℕ)) + ∑ p ∈ S_le, ((1 : ℝ) / (p : ℕ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun p => B < p)]
  have hle_bound : ∑ p ∈ S_le, ((1 : ℝ) / (p : ℕ)) ≤ (B + 1 : ℕ) := by
    have hsub : S_le ⊆ Finset.range (B + 1) := by
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    calc ∑ p ∈ S_le, ((1 : ℝ) / (p : ℕ))
        ≤ ∑ _p ∈ S_le, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_all := (Finset.mem_filter.mp hp).1
          rcases Finset.mem_image.mp hp_all with ⟨q, _, rfl⟩
          have hq1 : (1 : ℝ) ≤ (q.val : ℕ) := by exact_mod_cast q.prop.one_le
          exact div_le_one_of_le₀ hq1 (by positivity)
      _ = (S_le.card : ℝ) := by simp
      _ ≤ ((Finset.range (B + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (B + 1 : ℕ) := by simp
  refine ⟨S_gt, ?_, ?_⟩
  · intro p hp
    have ⟨hp_all, hgt⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_image.mp hp_all with ⟨q, _, rfl⟩
    exact ⟨q.prop, hgt⟩
  · have hreal : (M : ℝ) ≤ ∑ p ∈ S_gt, ((1 : ℝ) / (p : ℕ)) := by
      have hMle : (M : ℝ) ≤ ((max M 0 : ℚ) : ℝ) := by exact_mod_cast le_max_left M 0
      linarith
    have hcast : ((∑ p ∈ S_gt, (1 / (p : ℚ)) : ℚ) : ℝ) = ∑ p ∈ S_gt, ((1 : ℝ) / (p : ℕ)) := by
      push_cast
      rfl
    rw [← hcast] at hreal
    exact_mod_cast hreal

/-- For any `1 < L < U` and `0 < K`, there exists an odd `n ≥ 2` coprime to `K` with
    `L ≤ σ 1 n / n < U`. -/
lemma exists_odd_coprime_sigma_ratio_in_Ico {L U : ℚ} (h1L : 1 < L) (hLU : L < U)
    {K : ℕ} (hK : 0 < K) :
    ∃ n : ℕ, 2 ≤ n ∧ Odd n ∧ Nat.Coprime n K ∧ L ≤ (σ 1 n : ℚ) / n ∧ (σ 1 n : ℚ) / n < U := by
  classical
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge (L / (U - L))
  set B : ℕ := max (max 2 K) (max 1 B₀)
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 K) (le_max_left _ _)
  have hBK : K ≤ B := le_trans (le_max_right 2 K) (le_max_left _ _)
  have hB1 : 1 ≤ B := le_trans (le_max_left 1 B₀) (le_max_right _ _)
  have hB_rat : L / (U - L) ≤ (B : ℚ) :=
    hB₀.trans (by exact_mod_cast le_trans (le_max_right 1 B₀) (le_max_right _ _))
  obtain ⟨S₀, hS₀_p, hS₀_sum⟩ := exists_finset_primes_gt_sum_ge B L
  have hS₀_prod : L ≤ ∏ p ∈ S₀, (1 + 1 / (p : ℚ)) := by
    have h1 := one_add_sum_le_prod_one_add S₀ (fun p => 1 / (p : ℚ)) (fun _ _ => by positivity)
    linarith
  have hex : ∃ m : ℕ, ∃ S : Finset ℕ, S.card = m ∧ (∀ p ∈ S, p.Prime ∧ B < p) ∧
      L ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    ⟨S₀.card, S₀, rfl, hS₀_p, hS₀_prod⟩
  let m₀ := Nat.find hex
  obtain ⟨S, hS_card, hS_p, hS_ge⟩ := Nat.find_spec hex
  have hS_nonempty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp at hS_ge
    linarith
  obtain ⟨q, hq⟩ := hS_nonempty
  have hS_erase_lt : ∏ p ∈ S.erase q, (1 + 1 / (p : ℚ)) < L := by
    by_contra hge
    push Not at hge
    have hcard_lt : (S.erase q).card < m₀ := by
      rw [Finset.card_erase_of_mem hq]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨q, hq⟩
      omega
    exact Nat.find_min hex hcard_lt ⟨S.erase q, rfl,
      fun p hp => hS_p p (Finset.mem_of_mem_erase hp), hge⟩
  have hq_gt : B < q := (hS_p q hq).2
  have hB_pos : (0 : ℚ) < B := by exact_mod_cast hB1
  have hS_lt : ∏ p ∈ S, (1 + 1 / (p : ℚ)) < U := by
    rw [← Finset.mul_prod_erase S _ hq]
    have hq_step : 1 + 1 / (q : ℚ) < 1 + 1 / (B : ℚ) := by
      have : (B : ℚ) < (q : ℚ) := by exact_mod_cast hq_gt
      have : 1 / (q : ℚ) < 1 / (B : ℚ) := one_div_lt_one_div_of_lt hB_pos this
      linarith
    have hstep1 : (1 + 1 / (q : ℚ)) * ∏ p ∈ S.erase q, (1 + 1 / (p : ℚ)) <
        (1 + 1 / (B : ℚ)) * L := by
      have h1 : (1 + 1 / (q : ℚ)) * ∏ p ∈ S.erase q, (1 + 1 / (p : ℚ)) ≤
          (1 + 1 / (q : ℚ)) * L :=
        mul_le_mul_of_nonneg_left hS_erase_lt.le (by positivity)
      have h2 : (1 + 1 / (q : ℚ)) * L < (1 + 1 / (B : ℚ)) * L :=
        mul_lt_mul_of_pos_right hq_step (by linarith)
      exact lt_of_le_of_lt h1 h2
    have hstep2 : (1 + 1 / (B : ℚ)) * L ≤ U := by
      have hUL : 0 < U - L := sub_pos.mpr hLU
      have hmul : L ≤ (B : ℚ) * (U - L) := (div_le_iff₀ hUL).mp hB_rat
      have hdiv : L / (B : ℚ) ≤ U - L := (div_le_iff₀ hB_pos).mpr (by linarith)
      linarith [show (1 + 1 / (B : ℚ)) * L = L + L / (B : ℚ) by ring]
    exact lt_of_lt_of_le hstep1 hstep2
  set n : ℕ := ∏ p ∈ S, p
  refine ⟨n, ?_, ?_, ?_, ?_, ?_⟩
  · have hq_ge2 : 2 ≤ q := (hS_p q hq).1.two_le
    have hq_dvd : q ∣ n := Finset.dvd_prod_of_mem _ hq
    have hn_pos : 0 < n := Finset.prod_pos fun p hp => (hS_p p hp).1.pos
    exact hq_ge2.trans (Nat.le_of_dvd hn_pos hq_dvd)
  · rw [Nat.odd_iff]
    have hcop2 : Nat.Coprime n 2 := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hp_p := (hS_p p hp).1
      have hp_gt2 : 2 < p := lt_of_le_of_lt hB2 (hS_p p hp).2
      exact (Nat.coprime_primes hp_p Nat.prime_two).mpr (by omega)
    have hnot2 : ¬ 2 ∣ n := fun h => by
      have := Nat.dvd_gcd h (dvd_refl 2)
      rw [hcop2.gcd_eq_one] at this
      omega
    omega
  · refine Nat.Coprime.prod_left fun p hp => ?_
    have hp_p := (hS_p p hp).1
    have hp_gtK : K < p := lt_of_le_of_lt hBK (hS_p p hp).2
    refine hp_p.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have := Nat.le_of_dvd hK hdvd
    omega
  · rw [sigma_div_prod_primes S (fun p hp => (hS_p p hp).1)]
    exact hS_ge
  · rw [sigma_div_prod_primes S (fun p hp => (hS_p p hp).1)]
    exact hS_lt

theorem no_nonpow2_almost_perfect_of_conjecture_1
    (hconj : ∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo) :
    ¬ ∃ k : ℕ, AlmostPerfectNumbers.AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r := by
  classical
  intro hex
  let k₀ := Nat.find hex
  have hk₀_spec : AlmostPerfectNumbers.AlmostPerfect k₀ ∧ ¬ ∃ r : ℕ, k₀ = 2 ^ r :=
    Nat.find_spec hex
  have hk₀_ap : 1 + σ 1 k₀ = 2 * k₀ := hk₀_spec.1
  have hk₀_notpow : ¬ ∃ r : ℕ, k₀ = 2 ^ r := hk₀_spec.2
  have hk₀_ne0 : k₀ ≠ 0 := by
    rintro h0
    rw [h0] at hk₀_ap
    simp at hk₀_ap
  have hk₀_ne1 : k₀ ≠ 1 := fun h1 => hk₀_notpow ⟨0, by simp [h1]⟩
  have hk₀_ne3 : k₀ ≠ 3 := by
    rintro h3
    rw [h3] at hk₀_ap
    have : σ 1 3 = 4 := by decide
    omega
  have hk₀_ge2 : 2 ≤ k₀ := by omega
  set m := Nat.log 2 k₀
  have hpow_le : 2 ^ m ≤ k₀ := Nat.pow_log_le_self 2 hk₀_ne0
  have hpow_lt : 2 ^ m < k₀ := by
    rcases eq_or_lt_of_le hpow_le with heq | hlt
    · exfalso; exact hk₀_notpow ⟨m, heq.symm⟩
    · exact hlt
  have hk₀_lt_pow : k₀ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k₀
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hk₀_lt_pow
    omega
  set L : ℚ := (2 * k₀ : ℚ) / (2 * k₀ - 1)
  set U : ℚ := (2 * (2 ^ m : ℕ) : ℚ) / (2 * (2 ^ m : ℕ) - 1)
  have h2m_ge2 : (2 : ℚ) ≤ (2 ^ m : ℕ) := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge1
    exact_mod_cast this
  have h2m_lt_k₀ : ((2 ^ m : ℕ) : ℚ) < (k₀ : ℚ) := by exact_mod_cast hpow_lt
  have h1L : 1 < L := by
    dsimp only [L]
    rw [one_lt_div (by linarith)]
    linarith
  have hLU : L < U := by
    dsimp only [L, U]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨n, hn2, hodd, hcop, hL_le, hU_lt⟩ :=
    exists_odd_coprime_sigma_ratio_in_Ico h1L hLU (by omega : 0 < k₀)
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hisLeast : IsLeast {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} k₀ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [deficient_iff_sigma]
      exact ⟨by omega, by omega⟩
    · rw [nonDeficient_iff_sigma]
      refine ⟨by positivity, ?_⟩
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop.symm]
      have hrat : (2 * (k₀ * n : ℕ) : ℚ) ≤ (σ 1 k₀ * σ 1 n : ℕ) := by
        have hsig_k₀ : (σ 1 k₀ : ℚ) = 2 * k₀ - 1 := by
          have : (1 + σ 1 k₀ : ℚ) = 2 * k₀ := by exact_mod_cast hk₀_ap
          linarith
        have h1 : L * n ≤ σ 1 n := (le_div_iff₀ hn_pos).mp hL_le
        have h2 : (2 * k₀ - 1 : ℚ) * L = 2 * k₀ := by
          dsimp only [L]
          field_simp [show (2 * (k₀ : ℚ) - 1) ≠ 0 by linarith]
        push_cast
        rw [hsig_k₀]
        nlinarith
      exact_mod_cast hrat
    · intro j ⟨hj_def, hjn_nondef⟩
      by_contra hlt
      push Not at hlt
      have hj_pos : 0 < j := (deficient_iff_sigma.mp hj_def).1
      have hj_sig_lt : σ 1 j < 2 * j := (deficient_iff_sigma.mp hj_def).2
      have hjn_ge : 2 * (j * n) ≤ σ 1 (j * n) := (nonDeficient_iff_sigma.mp hjn_nondef).2
      have hjn_le : σ 1 (j * n) ≤ σ 1 j * σ 1 n := sigma_one_mul_le j n
      have hj_ratio : (σ 1 j : ℚ) / j ≤ (2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ) := by
        have hj_qpos : (0 : ℚ) < j := by exact_mod_cast hj_pos
        by_cases hpow : ∃ r : ℕ, j = 2 ^ r
        · obtain ⟨r, rfl⟩ := hpow
          have hr_le : r ≤ m := by
            by_contra hrm
            push Not at hrm
            have : 2 ^ (m + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hrm
            omega
          have h2r_le : (2 ^ r : ℕ) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hr_le
          have h2r_pos : (0 : ℚ) < (2 ^ r : ℕ) := by
            exact_mod_cast Nat.pow_pos (a := 2) (n := r) (by decide)
          have hsig_2r : (σ 1 (2 ^ r) : ℚ) = 2 * (2 ^ r : ℕ) - 1 := by
            rw [sigma_one_two_pow]
            have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
            have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            zify [h1]
            ring
          rw [hsig_2r, div_le_div_iff₀ h2r_pos (by linarith)]
          have hle_q : ((2 ^ r : ℕ) : ℚ) ≤ (2 ^ m : ℕ) := by exact_mod_cast h2r_le
          nlinarith
        · have hnot_ap : ¬ AlmostPerfectNumbers.AlmostPerfect j :=
            fun hap => Nat.find_min hex hlt ⟨hap, hpow⟩
          unfold AlmostPerfectNumbers.AlmostPerfect at hnot_ap
          have hj_sig_le : σ 1 j + 2 ≤ 2 * j := by omega
          have hj_lt_2pow : j < 2 * 2 ^ m := by
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            omega
          rw [div_le_div_iff₀ hj_qpos (by linarith)]
          have hq1 : (σ 1 j : ℚ) + 2 ≤ 2 * j := by exact_mod_cast hj_sig_le
          have hq2 : (j : ℚ) < 2 * (2 ^ m : ℕ) := by exact_mod_cast hj_lt_2pow
          nlinarith
      have hcontra_rat : ((σ 1 j * σ 1 n : ℕ) : ℚ) < (2 * (j * n : ℕ) : ℚ) := by
        have hj_qpos : (0 : ℚ) < j := by exact_mod_cast hj_pos
        have hsig_j_le : (σ 1 j : ℚ) ≤ ((2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ)) * j :=
          (div_le_iff₀ hj_qpos).mp hj_ratio
        have hsig_n_lt : (σ 1 n : ℚ) < U * n := (div_lt_iff₀ hn_pos).mp hU_lt
        have hprod_eq : ((2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ)) * U = 2 := by
          dsimp only [U]
          have hne1 : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by linarith
          have hne2 : (2 * ((2 ^ m : ℕ) : ℚ) - 1) ≠ 0 := by linarith
          field_simp [hne1, hne2]
        have hsig_n_pos : (0 : ℚ) < σ 1 n := by
          have := sigma_one_ge_add_one hn2
          exact_mod_cast (by omega : 0 < σ 1 n)
        push_cast
        calc (σ 1 j : ℚ) * σ 1 n
            ≤ (((2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ)) * j) * σ 1 n :=
              mul_le_mul_of_nonneg_right hsig_j_le hsig_n_pos.le
          _ < (((2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ)) * j) * (U * n) := by
              refine mul_lt_mul_of_pos_left hsig_n_lt ?_
              have : (0 : ℚ) < (2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ) :=
                div_pos (by linarith) (by linarith)
              positivity
          _ = (((2 * (2 ^ m : ℕ) - 1 : ℚ) / (2 ^ m : ℕ)) * U) * (j * n) := by ring
          _ = 2 * (j * n) := by rw [hprod_eq]
      have hcontra_nat : σ 1 j * σ 1 n < 2 * (j * n) := by exact_mod_cast hcontra_rat
      omega
  have ha_eq : a n = k₀ := hisLeast.csInf_eq
  rcases hconj n hn2 with h1 | h3 | hpow
  · rw [ha_eq] at h1; exact hk₀_ne1 h1
  · rw [ha_eq] at h3; exact hk₀_ne3 h3
  · rw [ha_eq] at hpow; exact hk₀_notpow hpow

/-- **Main Theorem 1**: `OeisA215926.conjecture_1` holds for all $n \ge 2$ if and only if
    every almost perfect number is a power of $2$. -/
theorem conjecture_1_iff_no_nonpow2_almost_perfect :
    (∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo) ↔
    ¬ (∃ k : ℕ, AlmostPerfectNumbers.AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r) :=
  ⟨no_nonpow2_almost_perfect_of_conjecture_1, conjecture_1_of_no_nonpow2_almost_perfect⟩

end OeisA215926
