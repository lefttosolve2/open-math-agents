import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H3
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H3`:
Every odd primitive abundant `n < 10^21` with `9` distinct prime factors, `3^14 ‖ n`, `5 ∣ n`, and `¬ 7 ∣ n`
is pseudoperfect.

Pure algebraic + AM-GM proof (zero search):
1. **Eliminating `25 ∣ n` via AM-GM on `m = n / 3`**:
   If `2 ≤ v_5(n)`, then `σ(5^a)/5^a ≥ 31/25`. Deficiency of `m = n / 3` gives
   `(σ(3^13)/3^13) * (31/25) * (1 + ∑_{p ∈ S} 1/p) ≤ σ(m)/m < 2`, so `∑_{p ∈ S} 1/p < 1/13`.
   By AM-GM on the 7 primes in `S`, `91^7 < ∏_{p ∈ S} p`, giving `10^21 < 3^14 * 25 * 91^7 < n < 10^21`.
2. **Hence `v_5(n) = 1` (`5 ‖ n`)**, so `6 = σ(5) ∣ σ(n)` and `3 ∣ (σ(n) - 2n)`.
3. **Ternary base coverage**:
   For `S(k) = {3^i, 5 * 3^i : 0 ≤ i ≤ k}`, induction on `k` shows every `w < 4 * 3^k` has either `w` or `w - 2`
   as a subset sum of `S(k)`. Consequently `S(14) ⊆ (3^14 * 5).divisors` covers every multiple of `3` in
   `[0, 4 * 3^14 - 3]`.
4. **Prime-power divisor-chain lifting**:
   Every `p ∈ S` satisfies `3 * p - 3 ≤ 4 * 3^14 - 3` (since the 6 other odd primes in `S` have product
   `≥ 11 * 13 * 15 * 17 * 19 * 21` and `n < 10^21`). Inductively adjoining each `p^{v_p(n)}` covers every
   multiple of `3` in `[0, (4 * 3^14 - 3) * ∏_{p ∈ S} p^{v_p(n)}]`.
5. **Closing**:
   Deficiency of `m = n / 3` yields `E = σ(n) - 2n < σ(n / 3^14) < 2 * (n / 3^14) < n` and
   `E ≤ (4 * 3^14 - 3) * ∏_{p ∈ S} p^{v_p(n)}`. Thus `E` is a subset sum of `n.properDivisors`, and its
   complement in `n.properDivisors` sums to `n`.
-/

open scoped BigOperators
open ArithmeticFunction

private lemma sigma_3_pow_13 : sigma 1 (3 ^ 13) = 2391484 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_3_pow_14 : sigma 1 (3 ^ 14) = 7174453 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_lt_two_mul_of_deficient {m : ℕ} (hm : m.Deficient) :
    sigma 1 m < 2 * m := by
  have hdef : ∑ i ∈ m.properDivisors, i < m := hm
  have hsum : ∑ i ∈ m.divisors, i = (∑ i ∈ m.properDivisors, i) + m :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 m = ∑ i ∈ m.divisors, i := by
    simp [sigma_apply]
  omega

private lemma two_mul_lt_sigma_of_abundant {n : ℕ} (hn : n.Abundant) :
    2 * n < sigma 1 n := by
  have hab : n < ∑ i ∈ n.properDivisors, i := hn
  have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by
    simp [sigma_apply]
  omega

private lemma sigma_prime_pow_ge_add_pred {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  have hsig : sigma 1 (p ^ e) = ∑ d ∈ (p ^ e).divisors, d := by simp [sigma_apply]
  rw [hsig]
  have hne : p ^ e ≠ p ^ (e - 1) := by
    have hlt : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hmem1 : p ^ e ∈ (p ^ e).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero e hp.ne_zero⟩
  have hmem2 : p ^ (e - 1) ∈ (p ^ e).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  have hsub : ({p ^ e, p ^ (e - 1)} : Finset ℕ) ⊆ (p ^ e).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  calc p ^ e + p ^ (e - 1)
      = ∑ d ∈ ({p ^ e, p ^ (e - 1)} : Finset ℕ), d := by rw [Finset.sum_pair hne]
    _ ≤ ∑ d ∈ (p ^ e).divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma sigma_five_pow_ge_of_two_le {a : ℕ} (ha : 2 ≤ a) :
    (31 : ℝ) / 25 ≤ (sigma 1 (5 ^ a) : ℝ) / (5 ^ a : ℝ) := by
  have h5a0 : (0 : ℝ) < (5 ^ a : ℝ) := by positivity
  rw [le_div_iff₀ h5a0]
  have hsig : sigma 1 (5 ^ a) = ∑ d ∈ (5 ^ a).divisors, d := by simp [sigma_apply]
  have hlt1 : 5 ^ (a - 2) < 5 ^ (a - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlt2 : 5 ^ (a - 1) < 5 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsub : ({5 ^ a, 5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ) ⊆ (5 ^ a).divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 5 (by omega), by positivity⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 5 (by omega), by positivity⟩
  have hsum3 : 5 ^ a + 5 ^ (a - 1) + 5 ^ (a - 2) ≤ sigma 1 (5 ^ a) := by
    rw [hsig]
    have h1 : 5 ^ a ∉ ({5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : 5 ^ (a - 1) ≠ 5 ^ (a - 2) := by omega
    have hle : ∑ d ∈ ({5 ^ a, 5 ^ (a - 1), 5 ^ (a - 2)} : Finset ℕ), d ≤
        ∑ d ∈ (5 ^ a).divisors, d := Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_insert h1, Finset.sum_pair h2] at hle
    omega
  have hcast : ((5 ^ a : ℕ) : ℝ) + ((5 ^ (a - 1) : ℕ) : ℝ) + ((5 ^ (a - 2) : ℕ) : ℝ) ≤
      (sigma 1 (5 ^ a) : ℝ) := by exact_mod_cast hsum3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hmul : (31 : ℝ) / 25 * (5 ^ (k + 2) : ℝ) =
      (5 ^ (k + 2) : ℝ) + (5 ^ (k + 1) : ℝ) + (5 ^ k : ℝ) := by
    simp only [pow_succ]
    ring
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [h1, h2] at hcast
  rw [hmul]
  simpa using hcast

private lemma sigma_prime_pow_div_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (1 : ℝ) + 1 / (p : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) / (p ^ e : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpe0 : (0 : ℝ) < (p ^ e : ℝ) := by positivity
  rw [le_div_iff₀ hpe0]
  have hnat : (p ^ e + p ^ (e - 1) : ℕ) ≤ sigma 1 (p ^ e) := sigma_prime_pow_ge_add_pred hp he
  have hcast : ((p ^ e : ℕ) : ℝ) + ((p ^ (e - 1) : ℕ) : ℝ) ≤ (sigma 1 (p ^ e) : ℝ) := by
    exact_mod_cast hnat
  have hmul : (1 + 1 / (p : ℝ)) * (p ^ e : ℝ) = (p ^ e : ℝ) + (p ^ (e - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [hmul]
  simpa using hcast

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ih' : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sigma_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    sigma 1 (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, sigma 1 (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have haP : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ f a) (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes haP (hsP p hp)).mpr hne).pow (f a) (f p)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsP]

private lemma sigma_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  exact sigma_prod_prime_pow m.primeFactors m.factorization (fun p hp => Nat.prime_of_mem_primeFactors hp)

/- Ternary base coverage for `S(k) = {3^i, 5 * 3^i : 0 ≤ i ≤ k}` -/

private def baseSet (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (fun i => 3 ^ i) ∪
    (Finset.range (k + 1)).image (fun i => 5 * 3 ^ i)

private lemma baseSet_subset_divisors (k : ℕ) : baseSet k ⊆ (3 ^ k * 5).divisors := by
  intro x hx
  simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
  rw [Nat.mem_divisors]
  rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨?_, by positivity⟩
    exact (Nat.pow_dvd_pow 3 (by omega)).trans (dvd_mul_right (3 ^ k) 5)
  · refine ⟨?_, by positivity⟩
    have h3 : 3 ^ i ∣ 3 ^ k := Nat.pow_dvd_pow 3 (by omega)
    rw [mul_comm (3 ^ k) 5]
    exact Nat.mul_dvd_mul_left 5 h3

private lemma baseSet_succ_subset (k : ℕ) :
    ({1, 5} : Finset ℕ) ⊆ baseSet (k + 1) ∧
    (baseSet k).image (3 * ·) ⊆ baseSet (k + 1) := by
  constructor
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases hx with rfl | rfl
    · exact Or.inl ⟨0, by omega, by norm_num⟩
    · exact Or.inr ⟨0, by omega, by norm_num⟩
  · intro x hx
    simp only [Finset.mem_image, baseSet, Finset.mem_union, Finset.mem_range] at hx ⊢
    rcases hx with ⟨y, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, rfl⟩
    · exact Or.inl ⟨i + 1, by omega, by rw [pow_succ]; ring⟩
    · exact Or.inr ⟨i + 1, by omega, by rw [pow_succ]; ring⟩

private lemma disjoint_15_mul3 (T : Finset ℕ) (S0 : Finset ℕ) (hS0 : S0 ⊆ ({1, 5} : Finset ℕ)) :
    Disjoint S0 (T.image (3 * ·)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hx15 := hS0 hx1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx15
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
  omega

private lemma sum_image_mul3 (T : Finset ℕ) :
    (T.image (3 * ·)).sum id = 3 * T.sum id := by
  have hinj : Function.Injective (fun x : ℕ => 3 * x) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  change ∑ x ∈ T, 3 * x = 3 * ∑ x ∈ T, x
  rw [← Finset.mul_sum]

private lemma baseSet_cover_inv (k : ℕ) :
    ∀ w < 4 * 3 ^ k,
      (∃ T ⊆ baseSet k, T.sum id = w) ∨ (2 ≤ w ∧ ∃ T ⊆ baseSet k, T.sum id = w - 2) := by
  induction k with
  | zero =>
    intro w hw
    have h1 : (1 : ℕ) ∈ baseSet 0 := by
      simp only [baseSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inl ⟨0, by omega, by norm_num⟩
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨∅, Finset.empty_subset _, by simp⟩
    · exact Or.inl ⟨{1}, Finset.singleton_subset_iff.mpr h1, by simp⟩
    · exact Or.inr ⟨by omega, ∅, Finset.empty_subset _, by simp⟩
    · exact Or.inr ⟨by omega, {1}, Finset.singleton_subset_iff.mpr h1, by simp⟩
  | succ k ih =>
    intro w hw
    obtain ⟨h15_sub, h3_sub⟩ := baseSet_succ_subset k
    have hq_lt : w / 3 < 4 * 3 ^ k := by rw [pow_succ] at hw; omega
    set q := w / 3
    set r := w % 3
    have hqr : 3 * q + r = w := Nat.div_add_mod w 3
    have hr_lt : r < 3 := Nat.mod_lt w (by omega)
    have h15_1 : ({1} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
    have h15_5 : ({5} : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := by intro x hx; simp_all
    have h15_0 : (∅ : Finset ℕ) ⊆ ({1, 5} : Finset ℕ) := Finset.empty_subset _
    have lift : ∀ (S0 : Finset ℕ) (T : Finset ℕ), S0 ⊆ ({1, 5} : Finset ℕ) → T ⊆ baseSet k →
        (S0 ∪ T.image (3 * ·)) ⊆ baseSet (k + 1) ∧
          (S0 ∪ T.image (3 * ·)).sum id = S0.sum id + 3 * T.sum id := by
      intro S0 T hS0 hT
      refine ⟨Finset.union_subset (hS0.trans h15_sub) ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
      rw [Finset.sum_union (disjoint_15_mul3 T S0 hS0), sum_image_mul3]
    rcases ih q hq_lt with ⟨T, hT, hsum⟩ | ⟨hq2, T, hT, hsum⟩
    · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr | hr | hr
      · obtain ⟨hsub, hs⟩ := lift ∅ T h15_0 hT
        rw [hsum] at hs
        exact Or.inl ⟨_, hsub, by simp only [Finset.sum_empty, zero_add] at hs; omega⟩
      · obtain ⟨hsub, hs⟩ := lift {1} T h15_1 hT
        have h1sum : ({1} : Finset ℕ).sum id = 1 := by decide
        rw [h1sum, hsum] at hs
        exact Or.inl ⟨_, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift ∅ T h15_0 hT
        rw [hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by simp only [Finset.sum_empty, zero_add] at hs; omega⟩
    · have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr | hr | hr
      · obtain ⟨hsub, hs⟩ := lift {1, 5} T (Finset.Subset.refl _) hT
        have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
        rw [h15sum, hsum] at hs
        exact Or.inl ⟨_, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift {5} T h15_5 hT
        have h5sum : ({5} : Finset ℕ).sum id = 5 := by decide
        rw [h5sum, hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by omega⟩
      · obtain ⟨hsub, hs⟩ := lift {1, 5} T (Finset.Subset.refl _) hT
        have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
        rw [h15sum, hsum] at hs
        exact Or.inr ⟨by omega, _, hsub, by omega⟩

private def Covers3 (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ z ≤ L, 3 ∣ z → ∃ T ⊆ D, T.sum id = z

private lemma baseSet_covers3 (k : ℕ) :
    Covers3 (baseSet (k + 1)) (4 * 3 ^ (k + 1) - 3) := by
  intro z hz h3z
  obtain ⟨q, rfl⟩ := h3z
  have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hq_lt : q < 4 * 3 ^ k := by rw [pow_succ] at hz; omega
  obtain ⟨h15_sub, h3_sub⟩ := baseSet_succ_subset k
  rcases baseSet_cover_inv k q hq_lt with ⟨T, hT, hsum⟩ | ⟨hq2, T, hT, hsum⟩
  · refine ⟨T.image (3 * ·), (Finset.image_subset_image hT).trans h3_sub, ?_⟩
    rw [sum_image_mul3, hsum]
  · refine ⟨{1, 5} ∪ T.image (3 * ·),
      Finset.union_subset h15_sub ((Finset.image_subset_image hT).trans h3_sub), ?_⟩
    rw [Finset.sum_union (disjoint_15_mul3 T {1, 5} (Finset.Subset.refl _)), sum_image_mul3, hsum]
    have h15sum : ({1, 5} : Finset ℕ).sum id = 6 := by decide
    rw [h15sum]
    omega

/- Prime-power divisor-chain lifting for `Covers3` -/

private lemma covers3_mul_prime_pow {u p e L : ℕ} (hp : p.Prime) (hu0 : 0 < u) (hpu : ¬ p ∣ u)
    (hD : Covers3 u.divisors L) (hpL : 3 * p - 3 ≤ L) :
    Covers3 (u * p ^ e).divisors (L * p ^ e) := by
  induction e with
  | zero => simpa using hD
  | succ e ih =>
    intro z hz h3z
    obtain ⟨k, rfl⟩ := h3z
    let q := k / p
    let r := k % p
    have hqr : p * q + r = k := Nat.div_add_mod k p
    have hr_lt : r < p := Nat.mod_lt k hp.pos
    have h3r_le : 3 * r ≤ L := by omega
    have h3q_le : 3 * q ≤ L * p ^ e := by
      have h1 : p * (3 * q) ≤ p * (L * p ^ e) := by
        calc p * (3 * q) = 3 * (p * q) := by ring
          _ ≤ 3 * (p * q + r) := by omega
          _ = 3 * k := by rw [hqr]
          _ ≤ L * p ^ (e + 1) := hz
          _ = p * (L * p ^ e) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left h1 hp.pos
    obtain ⟨T1, hT1, hsum1⟩ := ih (3 * q) h3q_le ⟨q, rfl⟩
    obtain ⟨T2, hT2, hsum2⟩ := hD (3 * r) h3r_le ⟨r, rfl⟩
    let T1' := T1.image (p * ·)
    have hup_ne : u * p ^ (e + 1) ≠ 0 := mul_ne_zero (Nat.ne_of_gt hu0) (pow_ne_zero _ hp.ne_zero)
    have hT1'_sub : T1' ⊆ (u * p ^ (e + 1)).divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hT1 hd)
      rw [Nat.mem_divisors]
      refine ⟨?_, hup_ne⟩
      have : p * d ∣ p * (u * p ^ e) := Nat.mul_dvd_mul_left p hd_dvd
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
    have hT2_sub : T2 ⊆ (u * p ^ (e + 1)).divisors := by
      intro x hx
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hT2 hx)
      rw [Nat.mem_divisors]
      exact ⟨hd_dvd.trans (dvd_mul_right u _), hup_ne⟩
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
      exact hpu ((dvd_mul_right p d).trans hxu)
    have hsum1' : T1'.sum id = p * (3 * q) := by
      have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change ∑ d ∈ T1, p * d = p * (3 * q)
      rw [← Finset.mul_sum]
      change p * T1.sum id = p * (3 * q)
      rw [hsum1]
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hsum1', hsum2]
    have : p * (3 * q) + 3 * r = 3 * (p * q + r) := by ring
    rw [this, hqr]

private lemma covers3_mul_finset_prime_pow (S : Finset ℕ) (f : ℕ → ℕ) {u0 L0 : ℕ}
    (hu0 : 0 < u0) (hD0 : Covers3 u0.divisors L0)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_cop : ∀ p ∈ S, ¬ p ∣ u0)
    (hS_bound : ∀ p ∈ S, 3 * p - 3 ≤ L0) :
    Covers3 (u0 * ∏ p ∈ S, p ^ f p).divisors (L0 * ∏ p ∈ S, p ^ f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hD0
  | insert q T hqT ih =>
    have hqP : q.Prime := hS_prime q (Finset.mem_insert_self q T)
    have hTP : ∀ p ∈ T, p.Prime := fun p hp => hS_prime p (Finset.mem_insert_of_mem hp)
    have hTcop : ∀ p ∈ T, ¬ p ∣ u0 := fun p hp => hS_cop p (Finset.mem_insert_of_mem hp)
    have hTbound : ∀ p ∈ T, 3 * p - 3 ≤ L0 := fun p hp => hS_bound p (Finset.mem_insert_of_mem hp)
    have ih' := ih hTP hTcop hTbound
    have hprod_pos : 0 < ∏ p ∈ T, p ^ f p :=
      Finset.prod_pos (fun p hp => pow_pos (hTP p hp).pos _)
    have hq_not_dvd : ¬ q ∣ (u0 * ∏ p ∈ T, p ^ f p) := by
      intro hdvd
      rcases hqP.dvd_mul.mp hdvd with h1 | h2
      · exact hS_cop q (Finset.mem_insert_self q T) h1
      · obtain ⟨p, hpT, hqp⟩ := (hqP.prime.dvd_finsetProd_iff _).mp h2
        have hqp' := hqP.dvd_of_dvd_pow hqp
        have heq := (Nat.prime_dvd_prime_iff_eq hqP (hTP p hpT)).mp hqp'
        exact hqT (heq ▸ hpT)
    have hq_le : 3 * q - 3 ≤ L0 * ∏ p ∈ T, p ^ f p := by
      calc 3 * q - 3 ≤ L0 := hS_bound q (Finset.mem_insert_self q T)
        _ = L0 * 1 := (mul_one L0).symm
        _ ≤ L0 * ∏ p ∈ T, p ^ f p := Nat.mul_le_mul_left L0 hprod_pos
    have hstep := covers3_mul_prime_pow (e := f q) hqP (Nat.mul_pos hu0 hprod_pos) hq_not_dvd ih' hq_le
    rw [Finset.prod_insert hqT]
    have heq1 : u0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = u0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    have heq2 : L0 * (q ^ f q * ∏ p ∈ T, p ^ f p) = L0 * (∏ p ∈ T, p ^ f p) * q ^ f q := by ring
    rw [heq1, heq2]
    exact hstep

/- Lower bound on the product of `k` distinct odd numbers `≥ a` -/

private lemma prod_odd_ge_of_card (k : ℕ) :
    ∀ (T : Finset ℕ) (a : ℕ), T.card = k → (∀ x ∈ T, Odd x) → (∀ x ∈ T, a ≤ x) →
      ∏ i ∈ Finset.range k, (a + 2 * i) ≤ ∏ x ∈ T, x := by
  induction k with
  | zero =>
    intro T a hcard _ _
    simp [Finset.card_eq_zero.mp hcard]
  | succ k ih =>
    intro T a hcard hodd hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.min' hne
    have hm_mem : m ∈ T := Finset.min'_mem T hne
    have hm_ge : a ≤ m := hge m hm_mem
    have hm_odd : Odd m := hodd m hm_mem
    have hcard' : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
    have hodd' : ∀ x ∈ T.erase m, Odd x := fun x hx => hodd x (Finset.mem_of_mem_erase hx)
    have hge' : ∀ x ∈ T.erase m, a + 2 ≤ x := by
      intro x hx
      have hne_xm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hm_le : m ≤ x := Finset.min'_le T x (Finset.mem_of_mem_erase hx)
      obtain ⟨r, hr⟩ := hm_odd
      obtain ⟨s, hs⟩ := hodd' x hx
      omega
    have ih' := ih (T.erase m) (a + 2) hcard' hodd' hge'
    rw [Finset.prod_range_succ']
    have hshift : ∏ i ∈ Finset.range k, (a + 2 * (i + 1)) = ∏ i ∈ Finset.range k, (a + 2 + 2 * i) := by
      refine Finset.prod_congr rfl fun i _ => by omega
    rw [hshift, mul_zero, add_zero, mul_comm, ← Finset.mul_prod_erase T (fun x => x) hm_mem]
    exact Nat.mul_le_mul hm_ge ih'

private lemma baseSet_covers3_14 : Covers3 (baseSet 14) 19131873 := by
  have h := baseSet_covers3 13
  have h2 : 4 * 3 ^ (13 + 1) - 3 = 19131873 := by norm_num
  rw [h2] at h
  exact h

private lemma sigma_five : sigma 1 5 = 6 := by decide

private lemma prod_six_odd : ∏ i ∈ Finset.range 6, (11 + 2 * i) = 14549535 := by
  norm_num [Finset.prod_range_succ]

private lemma v5_eq_one_of_v3_14 {n m : ℕ} {S : Finset ℕ}
    (hn : n < 10 ^ 21) (hm0 : m ≠ 0) (hm_def : sigma 1 m < 2 * m)
    (hS_card : S.card = 7)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p)
    (h5_epos : 1 ≤ n.factorization 5)
    (hn_fac_prod : n = 3 ^ 14 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hm_fac_prod : m = 3 ^ 13 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p))
    (hsig_m : sigma 1 m =
      sigma 1 (3 ^ 13) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p))) :
    n.factorization 5 = 1 := by
  by_contra hne1
  have ha2 : 2 ≤ n.factorization 5 := by omega
  have hsig_div_eq :
      (sigma 1 m : ℝ) / (m : ℝ) =
        ((sigma 1 (3 ^ 13) : ℝ) / (3 ^ 13 : ℝ)) *
        ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) *
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    rw [hsig_m, hm_fac_prod]
    push_cast
    rw [Finset.prod_div_distrib]
    ring
  have h3_val : (sigma 1 (3 ^ 13) : ℝ) / (3 ^ 13 : ℝ) = (2391484 : ℝ) / 1594323 := by
    rw [sigma_3_pow_13]; norm_num
  have h5_lb : (31 : ℝ) / 25 ≤ (sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ) :=
    sigma_five_pow_ge_of_two_le ha2
  have hS_prod_lb :
      ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) ≤
        ∏ p ∈ S, ((sigma 1 (p ^ n.factorization p) : ℝ) / (p ^ n.factorization p : ℝ)) := by
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    exact sigma_prime_pow_div_ge (hS_prime p hp) (hS_epos p hp)
  have hprod_ge_sum : (1 : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∏ p ∈ S, ((1 : ℝ) + 1 / (p : ℝ)) :=
    one_add_sum_le_prod_one_add S (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity)
  have hm_lt_two : (sigma 1 m : ℝ) / (m : ℝ) < 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [div_lt_iff₀ hm_pos]
    exact_mod_cast hm_def
  have hcomb :
      ((2391484 : ℝ) / 1594323) * ((31 : ℝ) / 25) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) < 2 := by
    have h1 : 0 ≤ (1 : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      have : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
      linarith
    have h2 :
        ((2391484 : ℝ) / 1594323) * ((31 : ℝ) / 25) ≤
          ((sigma 1 (3 ^ 13) : ℝ) / (3 ^ 13 : ℝ)) *
          ((sigma 1 (5 ^ n.factorization 5) : ℝ) / (5 ^ n.factorization 5 : ℝ)) := by
      rw [h3_val]
      exact mul_le_mul_of_nonneg_left h5_lb (by positivity)
    have h3 :
        ((2391484 : ℝ) / 1594323) * ((31 : ℝ) / 25) * (1 + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
          (sigma 1 m : ℝ) / (m : ℝ) := by
      rw [hsig_div_eq]
      exact mul_le_mul h2 (hprod_ge_sum.trans hS_prod_lb) h1 (by positivity)
    linarith
  have hsum_lt : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < (1 : ℝ) / 13 := by linarith
  have hamgm :
      ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) ≤
        ∑ p ∈ S, ((1 : ℝ) / 7) * ((1 : ℝ) / (p : ℝ)) := by
    refine Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / 7) (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) ?_ (fun _ _ => by positivity)
    rw [Finset.sum_const, hS_card, nsmul_eq_mul]
    norm_num
  have harith_lt : ∑ p ∈ S, ((1 : ℝ) / 7) * ((1 : ℝ) / (p : ℝ)) < (1 : ℝ) / 91 := by
    rw [← Finset.mul_sum]
    linarith
  have hgeom_lt : ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) < (1 : ℝ) / 91 :=
    lt_of_le_of_lt hamgm harith_lt
  have hpow_lt :
      (∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) < ((1 : ℝ) / 91) ^ (7 : ℕ) :=
    pow_lt_pow_left₀ hgeom_lt (Finset.prod_nonneg (fun _ _ => by positivity)) (by norm_num)
  have hgeom_pow :
      (∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) = ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hgeom_pow] at hpow_lt
  have hprod_S_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hS_prime p hp).pos)
  have hprod_inv : ∏ p ∈ S, ((1 : ℝ) / (p : ℝ)) = 1 / ∏ p ∈ S, (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hprod_inv] at hpow_lt
  have h91_lt : (91 : ℝ) ^ (7 : ℕ) < ∏ p ∈ S, (p : ℝ) := by
    have h91pos : (0 : ℝ) < (91 : ℝ) ^ (7 : ℕ) := by positivity
    rw [one_div_pow] at hpow_lt
    exact (one_div_lt_one_div hprod_S_pos h91pos).mp hpow_lt
  have hprod_le_pow : ∏ p ∈ S, p ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine Finset.prod_le_prod' fun p hp => ?_
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (hS_prime p hp).pos (hS_epos p hp)
  have h25_le_pow : 25 ≤ 5 ^ n.factorization 5 := by
    calc (25 : ℕ) = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) ha2
  have hn_lb_nat : 3 ^ 14 * (25 * ∏ p ∈ S, p) ≤ n := by
    rw [hn_fac_prod]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h25_le_pow hprod_le_pow)
  have hn_lb_real : (3 ^ 14 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) ≤ (n : ℝ) := by
    have h : ((3 ^ 14 * (25 * ∏ p ∈ S, p) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lb_nat
    push_cast at h
    linarith
  have h91_mul : (3 ^ 14 * 25 : ℝ) * (91 : ℝ) ^ (7 : ℕ) < (3 ^ 14 * 25 : ℝ) * ∏ p ∈ S, (p : ℝ) :=
    mul_lt_mul_of_pos_left h91_lt (by positivity)
  have hn_lt_real : (n : ℝ) < (10 ^ 21 : ℝ) := by exact_mod_cast hn
  have hnum : (10 ^ 21 : ℝ) ≤ (3 ^ 14 * 25 : ℝ) * (91 : ℝ) ^ (7 : ℕ) := by norm_num
  linarith

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro n hn hodd hab hprim h3 hcard h5 hn7 hv3
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    have : 0 < 0 := hab
    omega
  obtain ⟨m, hm_eq⟩ := h3
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm_eq
    exact hn0 hm_eq
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := sigma_lt_two_mul_of_deficient (hprim m hm_prop)
  -- Compare factorizations of n and m
  have hfac_n : n.factorization = (3 : ℕ).factorization + m.factorization := by
    rw [hm_eq]
    exact Nat.factorization_mul (by norm_num) hm0
  have hm_v3 : m.factorization 3 = 13 := by
    have h33 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self (by norm_num)
    have h := congrFun (congrArg DFunLike.coe hfac_n) 3
    simp only [Finsupp.add_apply, h33, hv3] at h
    omega
  have hm_vp : ∀ p, p ≠ 3 → m.factorization p = n.factorization p := by
    intro p hp3
    have h3p : (3 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization (by norm_num)]
      exact Finsupp.single_eq_of_ne hp3
    have h := congrFun (congrArg DFunLike.coe hfac_n) p
    simp only [Finsupp.add_apply, h3p, zero_add] at h
    omega
  have hm_pf : m.primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hm0, Nat.mem_primeFactors_of_ne_zero hn0]
    by_cases hp3 : p = 3
    · subst hp3
      constructor
      · intro _; exact ⟨by norm_num, ⟨m, hm_eq⟩⟩
      · intro _; exact ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega)⟩
    · constructor
      · intro ⟨hp, hpd⟩
        exact ⟨hp, hpd.trans ⟨3, by omega⟩⟩
      · intro ⟨hp, hpd⟩
        have hpos : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpd
        have hmpos : 0 < m.factorization p := by rw [hm_vp p hp3]; exact hpos
        exact ⟨hp, Nat.dvd_of_factorization_pos hmpos.ne'⟩
  -- Split primeFactors into {3, 5} and S (card 7)
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, ⟨m, hm_eq⟩⟩
  have h5_mem : 5 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨by norm_num, h5⟩
  set S : Finset ℕ := (n.primeFactors.erase 3).erase 5
  have h5_mem_e3 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩
  have h3_not_S : 3 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have h5_not_S : 5 ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hS_card : S.card = 7 := by
    rw [Finset.card_erase_of_mem h5_mem_e3, Finset.card_erase_of_mem h3_mem, hcard]
  have hpf_eq : n.primeFactors = insert 3 (insert 5 S) := by
    ext p
    simp only [S, Finset.mem_insert, Finset.mem_erase]
    by_cases h3p : p = 3
    · subst h3p; simp [h3_mem]
    · by_cases h5p : p = 5
      · subst h5p; simp [h5_mem]
      · simp [h3p, h5p]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hS_epos : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp => by
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have ⟨hpP, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hn0).mp hmem
    exact (hpP.dvd_iff_one_le_factorization hn0).mp hpd
  have hS_ne3 : ∀ p ∈ S, p ≠ 3 := fun p hp h => h3_not_S (h ▸ hp)
  have hS_ne5 : ∀ p ∈ S, p ≠ 5 := fun p hp h => h5_not_S (h ▸ hp)
  have h5_epos : 1 ≤ n.factorization 5 :=
    ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hn0).mp h5
  have h3_not_ins5 : 3 ∉ insert 5 S := by simp [h3_not_S]
  have hn_fac_prod : n = 3 ^ 14 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hv3] at h
    exact h.symm
  have hm_fac_prod : m = 3 ^ 13 * (5 ^ n.factorization 5 * ∏ p ∈ S, p ^ n.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)] at h
    have hprod : ∏ p ∈ S, p ^ m.factorization p = ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
    rw [hprod] at h
    exact h.symm
  have hsig_m : sigma 1 m =
      sigma 1 (3 ^ 13) * (sigma 1 (5 ^ n.factorization 5) * ∏ p ∈ S, sigma 1 (p ^ n.factorization p)) := by
    rw [sigma_eq_prod_primeFactors hm0, hm_pf, hpf_eq,
      Finset.prod_insert h3_not_ins5, Finset.prod_insert h5_not_S, hm_v3, hm_vp 5 (by norm_num)]
    congr 2
    exact Finset.prod_congr rfl (fun p hp => by rw [hm_vp p (hS_ne3 p hp)])
  -- Step 1: Rule out `2 ≤ n.factorization 5` via AM-GM on `m = n / 3`
  have ha_eq : n.factorization 5 = 1 :=
    v5_eq_one_of_v3_14 hn hm0 hm_def hS_card hS_prime hS_epos h5_epos hn_fac_prod hm_fac_prod hsig_m
  -- Step 2: Now `v_5(n) = 1`; derive `Covers3 n.divisors ((4 * 3^14 - 3) * ∏ p ∈ S, p ^ v_p(n))`
  set P := ∏ p ∈ S, p ^ n.factorization p
  have hn_eq_314 : n = 3 ^ 14 * 5 * P := by
    rw [hn_fac_prod, ha_eq, pow_one]; ring
  have hS_odd : ∀ p ∈ S, Odd p := fun p hp => by
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hpd : p ∣ n := ((Nat.mem_primeFactors_of_ne_zero hn0).mp hmem).2
    exact Odd.of_dvd_nat hodd hpd
  have hS_ge11 : ∀ p ∈ S, 11 ≤ p := fun p hp => by
    have hpP : p.Prime := hS_prime p hp
    have hpo : Odd p := hS_odd p hp
    have hne3 : p ≠ 3 := hS_ne3 p hp
    have hne5 : p ≠ 5 := hS_ne5 p hp
    have hne7 : p ≠ 7 := by
      intro h7
      have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      exact hn7 (h7 ▸ ((Nat.mem_primeFactors_of_ne_zero hn0).mp hmem).2)
    have h2le : 2 ≤ p := hpP.two_le
    obtain ⟨k, hk⟩ := hpo
    have hne9 : p ≠ 9 := by intro h9; rw [h9] at hpP; exact (by norm_num : ¬ Nat.Prime 9) hpP
    omega
  have hS_bound : ∀ p ∈ S, 3 * p - 3 ≤ 19131873 := fun p hp => by
    have hcard_er : (S.erase p).card = 6 := by
      rw [Finset.card_erase_of_mem hp, hS_card]
    have hprod_er : ∏ i ∈ Finset.range 6, (11 + 2 * i) ≤ ∏ q ∈ S.erase p, q :=
      prod_odd_ge_of_card 6 (S.erase p) 11 hcard_er
        (fun q hq => hS_odd q (Finset.mem_of_mem_erase hq))
        (fun q hq => hS_ge11 q (Finset.mem_of_mem_erase hq))
    rw [prod_six_odd] at hprod_er
    have hprod_S : p * 14549535 ≤ ∏ q ∈ S, q := by
      rw [← Finset.mul_prod_erase S (fun x => x) hp]
      exact Nat.mul_le_mul_left p hprod_er
    have hprod_le_P : ∏ q ∈ S, q ≤ P := by
      refine Finset.prod_le_prod' fun q hq => ?_
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (hS_prime q hq).pos (hS_epos q hq)
    have hmul_le : 3 ^ 14 * 5 * (p * 14549535) ≤ n := by
      rw [hn_eq_314]
      exact Nat.mul_le_mul_left _ (hprod_S.trans hprod_le_P)
    have h314 : (3 ^ 14 : ℕ) = 4782969 := by norm_num
    have h1021 : (10 ^ 21 : ℕ) = 1000000000000000000000 := by norm_num
    rw [h314] at hmul_le
    have hlt : 4782969 * 5 * (p * 14549535) < 1000000000000000000000 := by
      rw [← h1021]; exact lt_of_le_of_lt hmul_le hn
    omega
  have hS_cop_3145 : ∀ p ∈ S, ¬ p ∣ (3 ^ 14 * 5) := fun p hp hdvd => by
    have hpP := hS_prime p hp
    rcases hpP.dvd_mul.mp hdvd with h1 | h2
    · have h3p := hpP.dvd_of_dvd_pow h1
      exact hS_ne3 p hp ((Nat.prime_dvd_prime_iff_eq hpP (by norm_num)).mp h3p)
    · exact hS_ne5 p hp ((Nat.prime_dvd_prime_iff_eq hpP (by norm_num)).mp h2)
  have hD0 : Covers3 (3 ^ 14 * 5).divisors 19131873 := by
    intro z hz h3z
    obtain ⟨T, hT, hsum⟩ := baseSet_covers3_14 z hz h3z
    exact ⟨T, hT.trans (baseSet_subset_divisors 14), hsum⟩
  have hDn : Covers3 n.divisors (19131873 * P) := by
    rw [hn_eq_314]
    exact covers3_mul_finset_prime_pow S n.factorization (by positivity) hD0 hS_prime hS_cop_3145 hS_bound
  -- Step 3: Show `E = σ(n) - 2n` satisfies `3 ∣ E`, `E < n`, and `E ≤ 19131873 * P`
  set u := 5 * P
  have hcop_314_u : Nat.Coprime (3 ^ 14) u := by
    have hcop35 : Nat.Coprime 3 5 := by norm_num
    have hcop3P : Nat.Coprime 3 P := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (hcop35.mul_right hcop3P).pow_left 14
  have hcop_313_u : Nat.Coprime (3 ^ 13) u := by
    have hcop35 : Nat.Coprime 3 5 := by norm_num
    have hcop3P : Nat.Coprime 3 P := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne3 p hp).symm).pow_right _
    exact (hcop35.mul_right hcop3P).pow_left 13
  have hn_u : n = 3 ^ 14 * u := by rw [hn_eq_314]; simp only [u]; ring
  have hm_u : m = 3 ^ 13 * u := by
    have h1 : 3 * m = 3 * (3 ^ 13 * u) := by rw [← hm_eq, hn_u]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hsig_n_u : sigma 1 n = sigma 1 (3 ^ 14) * sigma 1 u := by
    rw [hn_u, isMultiplicative_sigma.map_mul_of_coprime hcop_314_u]
  have hsig_m_u : sigma 1 m = sigma 1 (3 ^ 13) * sigma 1 u := by
    rw [hm_u, isMultiplicative_sigma.map_mul_of_coprime hcop_313_u]
  have hsig_u_lt : sigma 1 u < 2 * u := by
    have h1 : sigma 1 (3 ^ 13) * sigma 1 u < 2 * (3 ^ 13 * u) := by
      rw [← hsig_m_u, ← hm_u]; exact hm_def
    have h313 : (3 ^ 13 : ℕ) = 1594323 := by norm_num
    rw [sigma_3_pow_13, h313] at h1
    linarith
  set E := sigma 1 n - 2 * n
  have hE_lt_sig_u : E < sigma 1 u := by
    have h3m_lt : 3 * sigma 1 m < 2 * n := by linarith [hm_def, hm_eq]
    rw [hsig_m_u, sigma_3_pow_13] at h3m_lt
    have hsn : sigma 1 n = 7174453 * sigma 1 u := by rw [hsig_n_u, sigma_3_pow_14]
    have hadd : sigma 1 n < 2 * n + sigma 1 u := by linarith
    exact Nat.sub_lt_left_of_lt_add (le_of_lt (two_mul_lt_sigma_of_abundant hab)) (by linarith)
  have hE_le_L : E ≤ 19131873 * P := by
    have h1 : E < 10 * P := by
      have : 2 * u = 10 * P := by simp only [u]; ring
      linarith [hE_lt_sig_u, hsig_u_lt]
    have h2 : 10 * P ≤ 19131873 * P := Nat.mul_le_mul_right P (by norm_num)
    exact le_trans (le_of_lt h1) h2
  have hE_lt_n : E < n := by
    have hu_pos : 0 < u := by
      have hPpos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (hS_prime p hp).pos _)
      positivity
    have h1 : 2 * u < 3 ^ 14 * u := Nat.mul_lt_mul_of_pos_right (by norm_num) hu_pos
    rw [← hn_u] at h1
    exact lt_trans (lt_trans hE_lt_sig_u hsig_u_lt) h1
  have h3_dvd_E : 3 ∣ E := by
    have hcop_5_P : Nat.Coprime 5 P := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact ((Nat.coprime_primes (by norm_num) (hS_prime p hp)).mpr (hS_ne5 p hp).symm).pow_right _
    have hsig_u_div : 6 ∣ sigma 1 u := by
      rw [show u = 5 * P from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop_5_P, sigma_five]
      exact dvd_mul_right 6 _
    have h3_sig_n : 3 ∣ sigma 1 n := by
      rw [hsig_n_u]
      exact ((by norm_num : 3 ∣ 6).trans hsig_u_div).mul_left _
    have h3_2n : 3 ∣ 2 * n := dvd_mul_of_dvd_right ⟨m, hm_eq⟩ 2
    exact Nat.dvd_sub h3_sig_n h3_2n
  -- Step 4: Extract proper-divisor subset summing to E, and take complement in n.properDivisors
  obtain ⟨T, hT_div, hT_sum⟩ := hDn E hE_le_L h3_dvd_E
  have hT_prop : T ⊆ n.properDivisors := by
    intro d hd
    have hmem := Nat.mem_divisors.mp (hT_div hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hmem.1, ?_⟩
    have hd_le_E : d ≤ E := by
      rw [← hT_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact lt_of_le_of_lt hd_le_E hE_lt_n
  have h2n_lt_sig : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  have hprop_sum : (n.properDivisors).sum id = sigma 1 n - n := by
    have hsum : ∑ i ∈ n.divisors, i = (∑ i ∈ n.properDivisors, i) + n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hsig : sigma 1 n = ∑ i ∈ n.divisors, i := by simp [sigma_apply]
    change ∑ i ∈ n.properDivisors, i = sigma 1 n - n
    exact Nat.eq_sub_of_add_eq (hsig ▸ hsum).symm
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit : (n.properDivisors \ T).sum id + T.sum id = (n.properDivisors).sum id :=
    Finset.sum_sdiff hT_prop
  rw [hT_sum, hprop_sum] at hsplit
  change (n.properDivisors \ T).sum id = n
  have h1 : n + E = sigma 1 n - n := by
    simp only [E]
    clear * - h2n_lt_sig
    omega
  exact Nat.add_right_cancel (hsplit.trans h1.symm)
