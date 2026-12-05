import OMAStatements.S_mo_285378

namespace OMA.P_mo_285378

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_285378
open scoped NNReal ENNReal

/-! ### 1. Dyadic averages and Schauder tent functions on `[0, 1]` -/

/-- The average of `1_{[0, t]}` on the dyadic interval `[j / 2^N, (j+1) / 2^N]`. -/
noncomputable def avg (N j : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ N * max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - (j : ℝ) / (2 : ℝ) ^ N)

lemma avg_zero_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : avg 0 0 t = t := by
  simp [avg, min_eq_left ht1, max_eq_right ht0]

lemma avg_nonneg (N j : ℕ) (t : ℝ) : 0 ≤ avg N j t := by
  unfold avg
  positivity

lemma avg_le_one (N j : ℕ) (t : ℝ) : avg N j t ≤ 1 := by
  unfold avg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hle : max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - (j : ℝ) / (2 : ℝ) ^ N) ≤
      1 / (2 : ℝ) ^ N := by
    apply max_le
    · positivity
    · have hmin : min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
        min_le_right _ _
      linarith [show ((j : ℝ) + 1) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N by ring]
  calc (2 : ℝ) ^ N * max 0 (min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - (j : ℝ) / (2 : ℝ) ^ N)
      ≤ (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hle hpos.le
    _ = 1 := by field_simp

lemma avg_eq_zero_of_le (N j : ℕ) {t : ℝ} (ht : t ≤ (j : ℝ) / (2 : ℝ) ^ N) :
    avg N j t = 0 := by
  unfold avg
  have hle : min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - (j : ℝ) / (2 : ℝ) ^ N ≤ 0 := by
    have : min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) ≤ t := min_le_left _ _
    linarith
  rw [max_eq_left hle, mul_zero]

lemma avg_eq_one_of_ge (N j : ℕ) {t : ℝ} (ht : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ t) :
    avg N j t = 1 := by
  unfold avg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [min_eq_right ht]
  have hsub : ((j : ℝ) + 1) / (2 : ℝ) ^ N - (j : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by ring
  rw [hsub, max_eq_right (by positivity)]
  field_simp

lemma avg_split (N j : ℕ) (t : ℝ) :
    avg N j t = (avg (N + 1) (2 * j) t + avg (N + 1) (2 * j + 1) t) / 2 := by
  unfold avg
  set a : ℝ := (j : ℝ) / (2 : ℝ) ^ N
  set m : ℝ := (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1)
  set b : ℝ := ((j : ℝ) + 1) / (2 : ℝ) ^ N
  have ha : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = a := by
    simp only [a, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring
  have hb : (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) = b := by
    simp only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    ring
  have hm_eq2 : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = m := by
    simp only [m, Nat.cast_add, Nat.cast_one]
  have ham : a ≤ m := by
    rw [← ha]
    have : ((2 * j : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) + 1 := by linarith
    exact div_le_div_of_nonneg_right this (by positivity)
  have hmb : m ≤ b := by
    rw [← hb]
    have : ((2 * j : ℕ) : ℝ) + 1 ≤ ((2 * j + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact div_le_div_of_nonneg_right this (by positivity)
  rw [ha, hb, hm_eq2, pow_succ]
  have hkey : max 0 (min t b - a) = max 0 (min t m - a) + max 0 (min t b - m) := by
    by_cases h1 : t ≤ a
    · simp only [min_eq_left (h1.trans (ham.trans hmb)), min_eq_left (h1.trans ham),
        max_eq_left (show t - a ≤ 0 by linarith), max_eq_left (show t - m ≤ 0 by linarith),
        add_zero]
    · push Not at h1
      by_cases h2 : t ≤ m
      · simp only [min_eq_left (h2.trans hmb), min_eq_left h2,
          max_eq_right (show 0 ≤ t - a by linarith), max_eq_left (show t - m ≤ 0 by linarith),
          add_zero]
      · push Not at h2
        by_cases h3 : t ≤ b
        · simp only [min_eq_left h3, min_eq_right h2.le,
            max_eq_right (show 0 ≤ t - a by linarith), max_eq_right (show 0 ≤ m - a by linarith),
            max_eq_right (show 0 ≤ t - m by linarith)]
          ring
        · push Not at h3
          simp only [min_eq_right h3.le, min_eq_right (hmb.trans h3.le),
            max_eq_right (show 0 ≤ b - a by linarith), max_eq_right (show 0 ≤ m - a by linarith),
            max_eq_right (show 0 ≤ b - m by linarith)]
          ring
  rw [hkey]
  ring

/-- The Schauder tent function at level `n` and dyadic index `k : Fin (2^n)`. -/
noncomputable def schauder (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ (n + 2) *
    (avg (n + 1) (2 * k.1) t - avg (n + 1) (2 * k.1 + 1) t)

lemma continuous_avg (N j : ℕ) : Continuous (avg N j) := by
  unfold avg
  fun_prop

lemma continuous_schauder (n : ℕ) (k : Fin (2 ^ n)) : Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul ((continuous_avg _ _).sub (continuous_avg _ _))

lemma schauder_zero (n : ℕ) (k : Fin (2 ^ n)) : schauder n k 0 = 0 := by
  unfold schauder
  rw [avg_eq_zero_of_le (n + 1) (2 * k.1) (by positivity),
    avg_eq_zero_of_le (n + 1) (2 * k.1 + 1) (by positivity), sub_self, mul_zero]

lemma schauder_eq_zero_of_le (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ}
    (ht : t ≤ (k.1 : ℝ) / (2 : ℝ) ^ n) : schauder n k t = 0 := by
  unfold schauder
  have h1 : t ≤ ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    calc t ≤ (k.1 : ℝ) / (2 : ℝ) ^ n := ht
      _ = ((2 * k.1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by push_cast; rw [pow_succ]; ring
  have h2 : t ≤ ((2 * k.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast; linarith
  rw [avg_eq_zero_of_le _ _ h1, avg_eq_zero_of_le _ _ h2, sub_self, mul_zero]

lemma schauder_eq_zero_of_ge (n : ℕ) (k : Fin (2 ^ n)) {t : ℝ}
    (ht : ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n ≤ t) : schauder n k t = 0 := by
  unfold schauder
  have h2 : (((2 * k.1 + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ t := by
    calc (((2 * k.1 + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1)
        = ((k.1 : ℝ) + 1) / (2 : ℝ) ^ n := by push_cast; rw [pow_succ]; ring
      _ ≤ t := ht
  have h1 : (((2 * k.1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ t := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h2
    push_cast; linarith
  rw [avg_eq_one_of_ge _ _ h1, avg_eq_one_of_ge _ _ h2, sub_self, mul_zero]

lemma abs_schauder_le (n : ℕ) (k : Fin (2 ^ n)) (t : ℝ) :
    |schauder n k t| ≤ (Real.sqrt 2)⁻¹ ^ (n + 2) := by
  unfold schauder
  have h0 : 0 ≤ (Real.sqrt 2)⁻¹ ^ (n + 2) := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  have hdiff : |avg (n + 1) (2 * k.1) t - avg (n + 1) (2 * k.1 + 1) t| ≤ 1 := by
    rw [abs_le]
    have ha0 := avg_nonneg (n + 1) (2 * k.1) t
    have ha1 := avg_le_one (n + 1) (2 * k.1) t
    have hb0 := avg_nonneg (n + 1) (2 * k.1 + 1) t
    have hb1 := avg_le_one (n + 1) (2 * k.1 + 1) t
    constructor <;> linarith
  calc (Real.sqrt 2)⁻¹ ^ (n + 2) * |avg (n + 1) (2 * k.1) t - avg (n + 1) (2 * k.1 + 1) t|
      ≤ (Real.sqrt 2)⁻¹ ^ (n + 2) * 1 := mul_le_mul_of_nonneg_left hdiff h0
    _ = (Real.sqrt 2)⁻¹ ^ (n + 2) := mul_one _

/-- At most one `k : Fin (2^n)` has `schauder n k t ≠ 0`. -/
lemma schauder_disjoint (n : ℕ) (k₁ k₂ : Fin (2 ^ n)) (t : ℝ) (hne : k₁ ≠ k₂)
    (h1 : schauder n k₁ t ≠ 0) : schauder n k₂ t = 0 := by
  have hlt1 : (k₁.1 : ℝ) / (2 : ℝ) ^ n < t := by
    by_contra hle; push Not at hle
    exact h1 (schauder_eq_zero_of_le n k₁ hle)
  have hlt2 : t < ((k₁.1 : ℝ) + 1) / (2 : ℝ) ^ n := by
    by_contra hge; push Not at hge
    exact h1 (schauder_eq_zero_of_ge n k₁ hge)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hk : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
    apply schauder_eq_zero_of_le n k₂
    exact hlt2.le.trans (div_le_div_of_nonneg_right hk (by positivity))
  · have hk : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
    apply schauder_eq_zero_of_ge n k₂
    exact (div_le_div_of_nonneg_right hk (by positivity)).trans hlt1.le

/-- Uniform layer bound: if `∀ k, |c k| ≤ M`, then `|∑ k, c k * schauder n k t| ≤ M * (√2)⁻¹^(n+2)`. -/
lemma abs_sum_schauder_le (n : ℕ) (c : Fin (2 ^ n) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k, |c k| ≤ M) (t : ℝ) :
    |∑ k : Fin (2 ^ n), c k * schauder n k t| ≤ M * (Real.sqrt 2)⁻¹ ^ (n + 2) := by
  by_cases hex : ∃ k : Fin (2 ^ n), schauder n k t ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · rw [abs_mul]
      exact mul_le_mul (hc k₀) (abs_schauder_le n k₀ t) (abs_nonneg _) hM
    · intro k _ hne
      rw [schauder_disjoint n k₀ k t hne.symm hk₀, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  · push Not at hex
    have hsum : ∑ k : Fin (2 ^ n), c k * schauder n k t = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hex k, mul_zero]
    rw [hsum, abs_zero]
    positivity

/-- Exact Parseval telescoping identity for Schauder functions on `[0, 1]`. -/
lemma schauder_parseval_step (n : ℕ) (s t : ℝ) :
    ∑ j ∈ Finset.range (2 ^ (n + 1)), (2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) j s * avg (n + 1) j t -
    ∑ j ∈ Finset.range (2 ^ n), (2 : ℝ)⁻¹ ^ n * avg n j s * avg n j t =
    ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t := by
  have h2pow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpair : ∑ j ∈ Finset.range (2 ^ (n + 1)),
      (2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) j s * avg (n + 1) j t =
      ∑ j ∈ Finset.range (2 ^ n),
        ((2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) (2 * j) s * avg (n + 1) (2 * j) t +
         (2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) (2 * j + 1) s * avg (n + 1) (2 * j + 1) t) := by
    rw [h2pow]
    induction (2 ^ n) with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, add_assoc]
  rw [hpair, ← Finset.sum_sub_distrib]
  simp_rw [schauder]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((Real.sqrt 2)⁻¹ ^ (n + 2) * (avg (n + 1) (2 * k) s - avg (n + 1) (2 * k + 1) s)) *
      ((Real.sqrt 2)⁻¹ ^ (n + 2) * (avg (n + 1) (2 * k) t - avg (n + 1) (2 * k + 1) t)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [avg_split n j s, avg_split n j t]
  have hsq : ((Real.sqrt 2)⁻¹ ^ (n + 2)) * ((Real.sqrt 2)⁻¹ ^ (n + 2)) = (2 : ℝ)⁻¹ ^ (n + 2) := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc (2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) (2 * j) s * avg (n + 1) (2 * j) t +
      (2 : ℝ)⁻¹ ^ (n + 1) * avg (n + 1) (2 * j + 1) s * avg (n + 1) (2 * j + 1) t -
      (2 : ℝ)⁻¹ ^ n * ((avg (n + 1) (2 * j) s + avg (n + 1) (2 * j + 1) s) / 2) *
        ((avg (n + 1) (2 * j) t + avg (n + 1) (2 * j + 1) t) / 2)
      = (2 : ℝ)⁻¹ ^ (n + 2) *
          (avg (n + 1) (2 * j) s - avg (n + 1) (2 * j + 1) s) *
          (avg (n + 1) (2 * j) t - avg (n + 1) (2 * j + 1) t) := by
        rw [pow_succ, pow_succ]; ring
    _ = ((Real.sqrt 2)⁻¹ ^ (n + 2) * (avg (n + 1) (2 * j) s - avg (n + 1) (2 * j + 1) s)) *
        ((Real.sqrt 2)⁻¹ ^ (n + 2) * (avg (n + 1) (2 * j) t - avg (n + 1) (2 * j + 1) t)) := by
        rw [← hsq]; ring

lemma schauder_parseval (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s * t + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t =
    ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t := by
  induction N with
  | zero =>
    simp [avg_zero_zero hs0 hs1, avg_zero_zero ht0 ht1]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← schauder_parseval_step N s t]
    ring

lemma avg_sum_approx_min (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) :
    |∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t - min s t| ≤
      (2 : ℝ)⁻¹ ^ N := by
  set m : ℝ := min s t
  have hm0 : 0 ≤ m := le_min hs0 ht0
  have hm1 : m ≤ 1 := (min_le_left s t).trans hs1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  set k₀ : ℕ := Nat.floor (m * (2 : ℝ) ^ N)
  have hk₀_le : (k₀ : ℝ) ≤ m * (2 : ℝ) ^ N := Nat.floor_le (by positivity)
  have hk₀_lt : m * (2 : ℝ) ^ N < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₀_bound : k₀ ≤ 2 ^ N := by
    have : (k₀ : ℝ) ≤ (2 ^ N : ℕ) := by
      calc (k₀ : ℝ) ≤ m * (2 : ℝ) ^ N := hk₀_le
        _ ≤ 1 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_right hm1 h2pos.le
        _ = (2 ^ N : ℕ) := by simp
    exact_mod_cast this
  have hterm_lt : ∀ j, j < k₀ →
      (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t = (2 : ℝ)⁻¹ ^ N := by
    intro j hj
    have hj1 : ((j : ℝ) + 1) ≤ (k₀ : ℝ) := by exact_mod_cast hj
    have hdiv : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ m := by
      rw [div_le_iff₀ h2pos]
      exact hj1.trans hk₀_le
    rw [avg_eq_one_of_ge N j (hdiv.trans (min_le_left s t)),
      avg_eq_one_of_ge N j (hdiv.trans (min_le_right s t)), mul_one, mul_one]
  have hterm_gt : ∀ j, k₀ < j →
      (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t = 0 := by
    intro j hj
    have hj1 : (k₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hdiv : m ≤ (j : ℝ) / (2 : ℝ) ^ N := by
      rw [le_div_iff₀ h2pos]
      exact hk₀_lt.le.trans hj1
    rcases le_total s t with hst | hts
    · have hms : s ≤ (j : ℝ) / (2 : ℝ) ^ N := by simpa [m, min_eq_left hst] using hdiv
      rw [avg_eq_zero_of_le N j hms, mul_zero, zero_mul]
    · have hmt : t ≤ (j : ℝ) / (2 : ℝ) ^ N := by simpa [m, min_eq_right hts] using hdiv
      rw [avg_eq_zero_of_le N j hmt, mul_zero]
  have hterm_nonneg : ∀ j, 0 ≤ (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t := by
    intro j
    have := avg_nonneg N j s
    have := avg_nonneg N j t
    positivity
  have hterm_le : ∀ j, (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t ≤ (2 : ℝ)⁻¹ ^ N := by
    intro j
    have h1 := avg_nonneg N j s
    have h2 := avg_le_one N j s
    have h3 := avg_nonneg N j t
    have h4 := avg_le_one N j t
    have hprod : avg N j s * avg N j t ≤ 1 := by nlinarith
    calc (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t
        = (2 : ℝ)⁻¹ ^ N * (avg N j s * avg N j t) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ N * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (2 : ℝ)⁻¹ ^ N := mul_one _
  have hlower : (k₀ : ℝ) * (2 : ℝ)⁻¹ ^ N ≤
      ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t := by
    have hsub : Finset.range k₀ ⊆ Finset.range (2 ^ N) := Finset.range_mono hk₀_bound
    calc (k₀ : ℝ) * (2 : ℝ)⁻¹ ^ N
        = ∑ _j ∈ Finset.range k₀, (2 : ℝ)⁻¹ ^ N := by simp
      _ = ∑ j ∈ Finset.range k₀, (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t :=
          Finset.sum_congr rfl fun j hj => (hterm_lt j (Finset.mem_range.mp hj)).symm
      _ ≤ ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm_nonneg j
  have hupper : ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t ≤
      ((k₀ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N := by
    have hsplit : ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t ≤
        ∑ j ∈ Finset.range (k₀ + 1), (2 : ℝ)⁻¹ ^ N := by
      calc ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t
          = ∑ j ∈ (Finset.range (2 ^ N)).filter (· < k₀ + 1),
              (2 : ℝ)⁻¹ ^ N * avg N j s * avg N j t := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro j hj hnot
            simp only [Finset.mem_filter, hj, true_and, not_lt] at hnot
            exact hterm_gt j (by omega)
        _ ≤ ∑ j ∈ (Finset.range (2 ^ N)).filter (· < k₀ + 1), (2 : ℝ)⁻¹ ^ N :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ ≤ ∑ j ∈ Finset.range (k₀ + 1), (2 : ℝ)⁻¹ ^ N := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj
              simp only [Finset.mem_filter] at hj
              exact Finset.mem_range.mpr hj.2
            · intro _ _ _; positivity
    simpa [Nat.cast_add, Nat.cast_one] using hsplit
  have hm_ge : (k₀ : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ m := by
    rw [inv_pow, mul_inv_le_iff₀ h2pos]; exact hk₀_le
  have hm_le : m ≤ ((k₀ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N := by
    rw [inv_pow, le_mul_inv_iff₀ h2pos]; exact hk₀_lt.le
  rw [abs_le]
  constructor <;> linarith

lemma tendsto_schauder_parseval {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun N => s * t + ∑ n ∈ Finset.range N,
      ∑ k : Fin (2 ^ n), schauder n k s * schauder n k t) atTop (𝓝 (min s t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hgeom : Tendsto (fun N : ℕ => ((2 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, schauder_parseval N hs0 hs1 ht0 ht1]
  have h1 := avg_sum_approx_min N hs0 hs1 ht0
  have h2 : (2 : ℝ)⁻¹ ^ N < ε := by
    have := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact h1.trans_lt h2

/-! ### 2. Countable i.i.d. standard Gaussian probability space -/

/-- Index type for independent standard Gaussians across blocks `m : ℕ` and Haar basis indices. -/
abbrev Idx : Type := ℕ × Option (Σ n : ℕ, Fin (2 ^ n))

/-- Base sample space for Brownian motion construction. -/
abbrev Ω₀ : Type := Idx → ℝ

/-- Infinite product of standard Gaussian measures on `Ω₀`. -/
noncomputable def P₀ : Measure Ω₀ :=
  Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

instance : IsProbabilityMeasure P₀ := by
  unfold P₀; infer_instance

lemma iIndepFun_coord : iIndepFun (fun (i : Idx) (ω : Ω₀) => ω i) P₀ :=
  iIndepFun_infinitePi (X := fun (_ : Idx) (x : ℝ) => x) (fun _ => measurable_id)

lemma map_coord (i : Idx) : P₀.map (fun ω : Ω₀ => ω i) = gaussianReal 0 1 := by
  unfold P₀
  exact Measure.infinitePi_map_eval (μ := fun _ : Idx => gaussianReal 0 1) i

lemma map_const_mul_coord (a : ℝ) (i : Idx) :
    P₀.map (fun ω : Ω₀ => a * ω i) = gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a)) := by
  have hcomp : (fun ω : Ω₀ => a * ω i) = (fun x : ℝ => a * x) ∘ (fun ω : Ω₀ => ω i) := rfl
  have hm : Measurable (fun x : ℝ => a * x) := by fun_prop
  rw [hcomp, ← Measure.map_map hm (measurable_pi_apply i), map_coord, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

/-- Any finite linear combination of coordinates is centered Gaussian with variance `∑ (a i)^2`. -/
lemma map_linear_comb (s : Finset Idx) (a : Idx → ℝ) :
    P₀.map (fun ω : Ω₀ => ∑ i ∈ s, a i * ω i) =
      gaussianReal 0 (NNReal.mk (∑ i ∈ s, (a i) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Measure.map_const]
    simp
  | @insert j s hj ih =>
    have hfun : (fun ω : Ω₀ => ∑ i ∈ insert j s, a i * ω i) =
        (fun ω : Ω₀ => a j * ω j) + (fun ω : Ω₀ => ∑ i ∈ s, a i * ω i) := by
      ext ω; simp [Finset.sum_insert hj]
    rw [hfun]
    have hdisj : Disjoint ({j} : Finset Idx) s := Finset.disjoint_singleton_left.mpr hj
    have hind_fin := iIndepFun_coord.indepFun_finset ({j} : Finset Idx) s hdisj
      (fun _ => measurable_pi_apply _)
    have hind : IndepFun (fun ω : Ω₀ => a j * ω j) (fun ω : Ω₀ => ∑ i ∈ s, a i * ω i) P₀ := by
      let f₁ : (({j} : Finset Idx) → ℝ) → ℝ := fun g => a j * g ⟨j, Finset.mem_singleton_self j⟩
      let f₂ : (s → ℝ) → ℝ := fun g => ∑ i : s, a i.1 * g i
      have hf₁ : Measurable f₁ := measurable_const.mul (measurable_pi_apply _)
      have hf₂ : Measurable f₂ := Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (measurable_pi_apply i)
      have hcomp := hind_fin.comp hf₁ hf₂
      have heq1 : (f₁ ∘ fun (ω : Ω₀) (i : ({j} : Finset Idx)) => ω i.1) = fun ω => a j * ω j := rfl
      have heq2 : (f₂ ∘ fun (ω : Ω₀) (i : s) => ω i.1) = fun ω => ∑ i ∈ s, a i * ω i := by
        ext ω
        exact Finset.sum_attach s (fun i => a i * ω i)
      rwa [heq1, heq2] at hcomp
    rw [gaussianReal_add_gaussianReal_of_indepFun hind (map_const_mul_coord (a j) j) ih]
    congr 1
    · simp
    · ext
      simp [NNReal.coe_add, Finset.sum_insert hj]

/-! ### 3. Almost-sure uniform convergence via 6th-moment Borel–Cantelli -/

/-- Growth base `r = 2^(1/4)`. -/
noncomputable def rBase : ℝ := Real.sqrt (Real.sqrt 2)

lemma rBase_pos : 0 < rBase := by unfold rBase; positivity

lemma one_lt_rBase : 1 < rBase := by
  unfold rBase
  rw [Real.lt_sqrt (by norm_num), one_pow, Real.lt_sqrt (by norm_num)]
  norm_num

lemma rBase_sq : rBase ^ 2 = Real.sqrt 2 := by
  unfold rBase
  exact Real.sq_sqrt (by positivity)

lemma rBase_pow_four : rBase ^ 4 = 2 := by
  calc rBase ^ 4 = (rBase ^ 2) ^ 2 := by ring
    _ = (Real.sqrt 2) ^ 2 := by rw [rBase_sq]
    _ = 2 := Real.sq_sqrt (by norm_num)

lemma rBase_pow_six : rBase ^ 6 = 2 * Real.sqrt 2 := by
  calc rBase ^ 6 = rBase ^ 4 * rBase ^ 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [rBase_pow_four, rBase_sq]

lemma sixth_moment_lt_top : ∫⁻ x : ℝ, (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ) ∂gaussianReal 0 1 < ⊤ := by
  have hmem : MemLp id (6 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 6
  have hlt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
  simp only [ENNReal.coe_ofNat, ENNReal.toReal_ofNat, id_eq, one_div] at hlt
  have hpow : (∫⁻ a : ℝ, ‖a‖ₑ ^ (6 : ℝ) ∂gaussianReal 0 1) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  have heq : (fun a : ℝ => (‖a‖ₑ : ℝ≥0∞) ^ (6 : ℝ)) = fun a : ℝ => (‖a‖ₑ : ℝ≥0∞) ^ (6 : ℕ) := by
    ext a; exact_mod_cast ENNReal.rpow_natCast ‖a‖ₑ 6
  rwa [heq] at hpow

lemma measure_abs_coord_ge (i : Idx) {c : ℝ} (hc : 0 < c) :
    P₀ {ω : Ω₀ | c ≤ |ω i|} ≤
      (∫⁻ x : ℝ, (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ) ∂gaussianReal 0 1) / ENNReal.ofReal (c ^ 6) := by
  have hset : {ω : Ω₀ | c ≤ |ω i|} = (fun ω : Ω₀ => ω i) ⁻¹' {x : ℝ | c ≤ |x|} := rfl
  have hmeas_set : MeasurableSet ({x : ℝ | c ≤ |x|} : Set ℝ) :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  rw [hset, ← Measure.map_apply (measurable_pi_apply i) hmeas_set, map_coord]
  set μ := gaussianReal 0 1
  have hsub : {x : ℝ | c ≤ |x|} ⊆ {x : ℝ | ENNReal.ofReal (c ^ 6) ≤ (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le hx 6)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (f := fun x : ℝ => (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ))
    ((continuous_enorm.measurable.pow_const 6).aemeasurable)
    (ENNReal.ofReal (c ^ 6))
  have hc6_pos : ENNReal.ofReal (c ^ 6) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc6_top : ENNReal.ofReal (c ^ 6) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {x : ℝ | c ≤ |x|}
      ≤ μ {x : ℝ | ENNReal.ofReal (c ^ 6) ≤ (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ)} := measure_mono hsub
    _ ≤ (∫⁻ x : ℝ, (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ) ∂μ) / ENNReal.ofReal (c ^ 6) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc6_pos) (Or.inl hc6_top), mul_comm]
        exact hmarkov

/-- Bad event at block `m`, level `n`: some Gaussian coefficient exceeds `rBase^n`. -/
def badEvent (m n : ℕ) : Set Ω₀ :=
  ⋃ k : Fin (2 ^ n), {ω : Ω₀ | rBase ^ n ≤ |ω (m, some ⟨n, k⟩)|}

lemma measurableSet_badEvent (m n : ℕ) : MeasurableSet (badEvent m n) :=
  MeasurableSet.iUnion fun _ =>
    (isClosed_le continuous_const continuous_abs).measurableSet.preimage (measurable_pi_apply _)

lemma tsum_badEvent_ne_top (m : ℕ) : (∑' n : ℕ, P₀ (badEvent m n)) ≠ ⊤ := by
  set C : ℝ≥0∞ := ∫⁻ x : ℝ, (‖x‖ₑ : ℝ≥0∞) ^ (6 : ℕ) ∂gaussianReal 0 1
  have hC : C < ⊤ := sixth_moment_lt_top
  have hbound : ∀ n : ℕ, P₀ (badEvent m n) ≤ C * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := by
    intro n
    have hpos : 0 < rBase ^ n := pow_pos rBase_pos n
    calc P₀ (badEvent m n)
        ≤ ∑ k : Fin (2 ^ n), P₀ {ω : Ω₀ | rBase ^ n ≤ |ω (m, some ⟨n, k⟩)|} :=
          measure_iUnion_fintype_le P₀ _
      _ ≤ ∑ _k : Fin (2 ^ n), C / ENNReal.ofReal ((rBase ^ n) ^ 6) :=
          Finset.sum_le_sum fun k _ => measure_abs_coord_ge (m, some ⟨n, k⟩) hpos
      _ = (2 ^ n : ℕ) * (C / ENNReal.ofReal ((rBase ^ n) ^ 6)) := by simp
      _ = C * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := by
          have hr6 : (rBase ^ n) ^ 6 = (2 * Real.sqrt 2) ^ n := by
            rw [← pow_mul, mul_comm n 6, pow_mul, rBase_pow_six]
          rw [hr6, mul_pow, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.pow_ne_top (by simp)))]
          have h2eq : ((2 ^ n : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ n := by norm_cast
          rw [h2eq]
          have hinv : ((ENNReal.ofReal (Real.sqrt 2)) ^ n)⁻¹ =
              (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := by
            rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_pow]
          rw [hinv]
          have hcancel : (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp))
          calc (2 : ℝ≥0∞) ^ n * (C * (((2 : ℝ≥0∞) ^ n)⁻¹ * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n))
              = C * (((2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n)⁻¹) *
                  (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n) := by ring
            _ = C * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := by rw [hcancel, one_mul]
  have hlt : ENNReal.ofReal (Real.sqrt 2)⁻¹ < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact inv_lt_one_of_one_lt₀ h1
  have hsum_lt : (∑' n : ℕ, P₀ (badEvent m n)) < ⊤ := by
    calc ∑' n : ℕ, P₀ (badEvent m n)
        ≤ ∑' n : ℕ, C * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := ENNReal.tsum_le_tsum hbound
      _ = C * ∑' n : ℕ, (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ n := ENNReal.tsum_mul_left
      _ = C * (1 - ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hlt))
  exact hsum_lt.ne

/-- Good event at block `m`: eventually all coefficients at level `n` are `< rBase^n`. -/
def goodBlock (m : ℕ) : Set Ω₀ :=
  ⋃ N : ℕ, ⋂ n ≥ N, (badEvent m n)ᶜ

lemma measurableSet_goodBlock (m : ℕ) : MeasurableSet (goodBlock m) :=
  MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (measurableSet_badEvent m n).compl

lemma measure_goodBlock_compl (m : ℕ) : P₀ (goodBlock m)ᶜ = 0 := by
  have heq : (goodBlock m)ᶜ = Filter.limsup (badEvent m) atTop := by
    ext ω
    simp [goodBlock, Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  rw [heq]
  exact measure_limsup_atTop_eq_zero (tsum_badEvent_ne_top m)

/-- Full-measure good event across all blocks `m : ℕ`. -/
def goodAll : Set Ω₀ := ⋂ m : ℕ, goodBlock m

lemma measurableSet_goodAll : MeasurableSet goodAll :=
  MeasurableSet.iInter measurableSet_goodBlock

lemma measure_goodAll_compl : P₀ goodAllᶜ = 0 := by
  have heq : goodAllᶜ = ⋃ m : ℕ, (goodBlock m)ᶜ := by simp [goodAll]
  rw [heq]
  exact measure_iUnion_null measure_goodBlock_compl

lemma ae_goodAll : ∀ᵐ ω ∂P₀, ω ∈ goodAll := by
  rw [ae_iff]
  exact measure_goodAll_compl

/-! ### 4. Construction of continuous Brownian motion `BM` on `ℝ≥0` -/

/-- The `n`-th Schauder layer on block `m`. -/
noncomputable def layer (m n : ℕ) (t : ℝ) (ω : Ω₀) : ℝ :=
  ∑ k : Fin (2 ^ n), ω (m, some ⟨n, k⟩) * schauder n k t

lemma continuous_layer (m n : ℕ) (ω : Ω₀) : Continuous (fun t => layer m n t ω) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_schauder n k)

lemma measurable_layer (m n : ℕ) (t : ℝ) : Measurable (fun ω => layer m n t ω) :=
  Finset.measurable_sum _ fun _ _ => (measurable_pi_apply _).mul measurable_const

lemma layer_zero (m n : ℕ) (ω : Ω₀) : layer m n 0 ω = 0 := by
  unfold layer
  exact Finset.sum_eq_zero fun k _ => by rw [schauder_zero, mul_zero]

lemma abs_layer_le_of_good {m : ℕ} {ω : Ω₀} (hω : ω ∈ goodBlock m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, |layer m n t ω| ≤ (2 : ℝ)⁻¹ * (rBase⁻¹) ^ n := by
  simp only [goodBlock, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, badEvent,
    not_exists, Set.mem_ofPred_eq, not_le] at hω
  obtain ⟨N, hN⟩ := hω
  refine ⟨N, fun n hn t => ?_⟩
  have hc : ∀ k : Fin (2 ^ n), |ω (m, some ⟨n, k⟩)| ≤ rBase ^ n := fun k => (hN n hn k).le
  have hle := abs_sum_schauder_le n (fun k => ω (m, some ⟨n, k⟩)) (pow_nonneg rBase_pos.le n) hc t
  have hr : rBase ^ n * (Real.sqrt 2)⁻¹ ^ (n + 2) = (2 : ℝ)⁻¹ * (rBase⁻¹) ^ n := by
    rw [pow_add, pow_two, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← rBase_sq, inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]
    have hpos : rBase ≠ 0 := rBase_pos.ne'
    have hpow : rBase ^ n * ((rBase ^ n) ^ 2)⁻¹ = (rBase⁻¹) ^ n := by
      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hpos), one_mul, inv_pow]
    calc rBase ^ n * (((rBase ^ n) ^ 2)⁻¹ * (2 : ℝ)⁻¹)
        = (2 : ℝ)⁻¹ * (rBase ^ n * ((rBase ^ n) ^ 2)⁻¹) := by ring
      _ = (2 : ℝ)⁻¹ * (rBase⁻¹) ^ n := by rw [hpow]
  rwa [hr] at hle

/-- The `N`-th partial sum on block `m`. -/
noncomputable def blockPartial (m N : ℕ) (t : ℝ) (ω : Ω₀) : ℝ :=
  ω (m, none) * t + ∑ n ∈ Finset.range N, layer m n t ω

/-- The Brownian block `B_m(t, ω)` (zero outside `goodAll`). -/
noncomputable def blockBM (m : ℕ) (t : ℝ) (ω : Ω₀) : ℝ := by
  classical
  exact if ω ∈ goodAll then ω (m, none) * t + ∑' n : ℕ, layer m n t ω else 0

lemma blockBM_zero (m : ℕ) (ω : Ω₀) : blockBM m 0 ω = 0 := by
  classical
  unfold blockBM
  split_ifs
  · simp [layer_zero]
  · rfl

lemma continuous_blockBM (m : ℕ) (ω : Ω₀) : Continuous (fun t => blockBM m t ω) := by
  classical
  unfold blockBM
  split_ifs with hω
  · have hgood : ω ∈ goodBlock m := Set.mem_iInter.mp hω m
    obtain ⟨N, hN⟩ := abs_layer_le_of_good hgood
    have hr_nn : 0 ≤ rBase⁻¹ := inv_nonneg.mpr rBase_pos.le
    refine (continuous_const.mul continuous_id).add ?_
    have hsum_split : ∀ t : ℝ,
        ∑' n : ℕ, layer m n t ω =
          (∑ n ∈ Finset.range N, layer m n t ω) + ∑' n : ℕ, layer m (n + N) t ω := by
      intro t
      have hsumm : Summable (fun n : ℕ => layer m n t ω) := by
        rw [← summable_nat_add_iff N]
        refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ * (rBase⁻¹) ^ (n + N)) ?_ ?_
        · exact ((summable_geometric_of_lt_one hr_nn
            (inv_lt_one_of_one_lt₀ one_lt_rBase)).comp_injective
            (add_left_injective N)).mul_left _
        · intro n
          simpa only [Real.norm_eq_abs] using hN (n + N) (Nat.le_add_left N n) t
      exact (hsumm.sum_add_tsum_nat_add N).symm
    simp_rw [hsum_split]
    refine (continuous_finsetSum _ fun n _ => continuous_layer m n ω).add ?_
    refine continuous_tsum (fun n => continuous_layer m (n + N) ω)
      (u := fun n => (2 : ℝ)⁻¹ * (rBase⁻¹) ^ (n + N)) ?_ ?_
    · exact ((summable_geometric_of_lt_one hr_nn
        (inv_lt_one_of_one_lt₀ one_lt_rBase)).comp_injective
        (add_left_injective N)).mul_left _
    · intro n t
      simpa only [Real.norm_eq_abs] using hN (n + N) (Nat.le_add_left N n) t
  · exact continuous_const

lemma tendsto_blockPartial (m : ℕ) (t : ℝ) {ω : Ω₀} (hω : ω ∈ goodAll) :
    Tendsto (fun N => blockPartial m N t ω) atTop (𝓝 (blockBM m t ω)) := by
  classical
  have hgood : ω ∈ goodBlock m := Set.mem_iInter.mp hω m
  obtain ⟨N₀, hN₀⟩ := abs_layer_le_of_good hgood
  have hr_nn : 0 ≤ rBase⁻¹ := inv_nonneg.mpr rBase_pos.le
  have hsumm : Summable (fun n : ℕ => layer m n t ω) := by
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_norm_bounded (g := fun n : ℕ => (2 : ℝ)⁻¹ * (rBase⁻¹) ^ (n + N₀)) ?_ ?_
    · exact ((summable_geometric_of_lt_one hr_nn
        (inv_lt_one_of_one_lt₀ one_lt_rBase)).comp_injective
        (add_left_injective N₀)).mul_left _
    · intro n
      simpa only [Real.norm_eq_abs] using hN₀ (n + N₀) (Nat.le_add_left N₀ n) t
  unfold blockPartial blockBM
  rw [if_pos hω]
  exact tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat

lemma measurable_blockPartial (m N : ℕ) (t : ℝ) : Measurable (fun ω => blockPartial m N t ω) :=
  ((measurable_pi_apply _).mul measurable_const).add
    (Finset.measurable_sum _ fun n _ => measurable_layer m n t)

lemma measurable_blockBM (m : ℕ) (t : ℝ) : Measurable (fun ω => blockBM m t ω) := by
  classical
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => if ω ∈ goodAll then blockPartial m N t ω else 0)
    (fun N => Measurable.ite measurableSet_goodAll (measurable_blockPartial m N t) measurable_const)
    (tendsto_pi_nhds.mpr fun ω => ?_)
  by_cases hω : ω ∈ goodAll
  · simp only [if_pos hω]
    exact tendsto_blockPartial m t hω
  · simp only [blockBM, if_neg hω]
    exact tendsto_const_nhds

/-- Clamp `t - m` into `[0, 1]`. -/
noncomputable def clampBlock (m : ℕ) (t : ℝ≥0) : ℝ :=
  min 1 (max 0 ((t : ℝ) - m))

lemma clampBlock_nonneg (m : ℕ) (t : ℝ≥0) : 0 ≤ clampBlock m t :=
  le_min zero_le_one (le_max_left _ _)

lemma clampBlock_le_one (m : ℕ) (t : ℝ≥0) : clampBlock m t ≤ 1 :=
  min_le_left _ _

lemma clampBlock_zero_of_ge {m : ℕ} {t : ℝ≥0} (h : (t : ℝ) ≤ m) : clampBlock m t = 0 := by
  unfold clampBlock
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

lemma clampBlock_one_of_le {m : ℕ} {t : ℝ≥0} (h : (m : ℝ) + 1 ≤ t) : clampBlock m t = 1 := by
  unfold clampBlock
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

lemma continuous_clampBlock (m : ℕ) : Continuous (clampBlock m) := by
  unfold clampBlock
  fun_prop

lemma sum_clampBlock {M : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ M) :
    ∑ m ∈ Finset.range M, clampBlock m t = (t : ℝ) := by
  induction M generalizing t with
  | zero =>
    have ht0 : (t : ℝ) = 0 := le_antisymm (by simpa using ht) t.2
    simp [ht0]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : (t : ℝ) ≤ M
    · rw [ih hle, clampBlock_zero_of_ge hle, add_zero]
    · push Not at hle
      have hM : ∑ m ∈ Finset.range M, clampBlock m t = (M : ℝ) := by
        calc ∑ m ∈ Finset.range M, clampBlock m t
            = ∑ _m ∈ Finset.range M, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun m hm => clampBlock_one_of_le ?_
              have : (m : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hm
              linarith
          _ = M := by simp
      have hlast : clampBlock M t = (t : ℝ) - M := by
        unfold clampBlock
        rw [max_eq_right (by linarith), min_eq_right (by push_cast at ht; linarith)]
      rw [hM, hlast]
      ring

lemma min_clampBlock (m : ℕ) (s t : ℝ≥0) :
    min (clampBlock m s) (clampBlock m t) = clampBlock m (min s t) := by
  rcases le_total s t with hst | hts
  · have hmono : clampBlock m s ≤ clampBlock m t := by
      unfold clampBlock
      exact min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right (by exact_mod_cast hst) _))
    rw [min_eq_left hmono, min_eq_left hst]
  · have hmono : clampBlock m t ≤ clampBlock m s := by
      unfold clampBlock
      exact min_le_min_left 1 (max_le_max_left 0 (sub_le_sub_right (by exact_mod_cast hts) _))
    rw [min_eq_right hmono, min_eq_right hts]

/-- Glued Brownian motion on `ℝ≥0` from independent `[0, 1]` blocks. -/
noncomputable def BM (t : ℝ≥0) (ω : Ω₀) : ℝ :=
  ∑ m ∈ Finset.range (Nat.floor (t : ℝ) + 1), blockBM m (clampBlock m t) ω

lemma BM_eq_sum_of_le {M : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ M) (ω : Ω₀) :
    BM t ω = ∑ m ∈ Finset.range M, blockBM m (clampBlock m t) ω := by
  unfold BM
  set K := Nat.floor (t : ℝ) + 1
  by_cases hKM : K ≤ M
  · exact Finset.sum_subset (Finset.range_mono hKM) fun m _ hnot => by
      have hm : (t : ℝ) ≤ m := by
        have hlt : (t : ℝ) < (K : ℝ) := by
          simpa [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t : ℝ)
        have hge : K ≤ m := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
        exact hlt.le.trans (by exact_mod_cast hge)
      rw [clampBlock_zero_of_ge hm, blockBM_zero]
  · push Not at hKM
    symm
    exact Finset.sum_subset (Finset.range_mono hKM.le) fun m _ hnot => by
      have hm : (t : ℝ) ≤ m := ht.trans (by exact_mod_cast Nat.le_of_not_lt (by simpa using hnot))
      rw [clampBlock_zero_of_ge hm, blockBM_zero]

lemma BM_zero (ω : Ω₀) : BM 0 ω = 0 := by
  rw [BM_eq_sum_of_le (M := 0) (by simp)]
  simp

lemma continuous_BM (ω : Ω₀) : Continuous (fun t : ℝ≥0 => BM t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  set M : ℕ := Nat.floor (t : ℝ) + 2
  have hlt : (t : ℝ) < M := by
    have := Nat.lt_floor_add_one (t : ℝ)
    push_cast [M]
    linarith
  have hopen : IsOpen {u : ℝ≥0 | (u : ℝ) < M} :=
    isOpen_lt NNReal.continuous_coe continuous_const
  have hmem : t ∈ {u : ℝ≥0 | (u : ℝ) < M} := hlt
  have hcont : Continuous (fun u : ℝ≥0 => ∑ m ∈ Finset.range M, blockBM m (clampBlock m u) ω) :=
    continuous_finsetSum _ fun m _ => (continuous_blockBM m ω).comp (continuous_clampBlock m)
  refine hcont.continuousAt.congr ?_
  filter_upwards [hopen.mem_nhds hmem] with u hu
  exact (BM_eq_sum_of_le (le_of_lt hu) ω).symm

lemma measurable_BM (t : ℝ≥0) : Measurable (BM t) :=
  Finset.measurable_sum _ fun m _ => measurable_blockBM m (clampBlock m t)

/-! ### 5. Proof that `BM` is a pre-Brownian motion on `(Ω₀, P₀)` -/

/-- The `N`-th finite-dimensional approximation on `M` blocks. -/
noncomputable def BMPartial (M N : ℕ) (t : ℝ≥0) (ω : Ω₀) : ℝ :=
  ∑ m ∈ Finset.range M, blockPartial m N (clampBlock m t) ω

/-- The finite index set of coordinates used by `BMPartial M N`. -/
def usedIdx (M N : ℕ) : Finset Idx :=
  (Finset.range M) ×ˢ
    (insert (none : Option (Σ n : ℕ, Fin (2 ^ n)))
      ((Finset.range N).biUnion fun n =>
        Finset.univ.image fun k : Fin (2 ^ n) => some ⟨n, k⟩))

/-- The coefficient of coordinate `idx` in `BMPartial M N t ω`. -/
noncomputable def bmCoeff (t : ℝ≥0) (idx : Idx) : ℝ :=
  match idx.2 with
  | none => clampBlock idx.1 t
  | some ⟨n, k⟩ => schauder n k (clampBlock idx.1 t)

lemma BMPartial_eq_sum (M N : ℕ) (t : ℝ≥0) (ω : Ω₀) :
    BMPartial M N t ω = ∑ idx ∈ usedIdx M N, bmCoeff t idx * ω idx := by
  classical
  unfold BMPartial blockPartial layer usedIdx
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hnot : (none : Option (Σ n : ℕ, Fin (2 ^ n))) ∉
      (Finset.range N).biUnion fun n =>
        Finset.univ.image fun k : Fin (2 ^ n) => some ⟨n, k⟩ := by
    simp
  rw [Finset.sum_insert hnot]
  congr 1
  · simp [bmCoeff, mul_comm]
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp [bmCoeff, mul_comm]
      · intro k₁ _ k₂ _ heq
        simpa using heq
    · intro n₁ _ n₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨k₁, rfl⟩ := hx1
      obtain ⟨k₂, heq⟩ := hx2
      have : n₂ = n₁ := congrArg Sigma.fst (Option.some.inj heq)
      exact hne this.symm

lemma sum_bmCoeff_mul (M N : ℕ) (s t : ℝ≥0) :
    ∑ idx ∈ usedIdx M N, bmCoeff s idx * bmCoeff t idx =
      ∑ m ∈ Finset.range M,
        (clampBlock m s * clampBlock m t +
          ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
            schauder n k (clampBlock m s) * schauder n k (clampBlock m t)) := by
  classical
  unfold usedIdx
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hnot : (none : Option (Σ n : ℕ, Fin (2 ^ n))) ∉
      (Finset.range N).biUnion fun n =>
        Finset.univ.image fun k : Fin (2 ^ n) => some ⟨n, k⟩ := by
    simp
  rw [Finset.sum_insert hnot]
  congr 1
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => rfl
    · intro k₁ _ k₂ _ heq
      simpa using heq
  · intro n₁ _ n₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    obtain ⟨k₁, rfl⟩ := hx1
    obtain ⟨k₂, heq⟩ := hx2
    exact hne (congrArg Sigma.fst (Option.some.inj heq)).symm

/-- Any finite linear combination `∑ t ∈ I, c t * BM t` has a centered Gaussian law
with variance `∑ s ∈ I, ∑ t ∈ I, c s * c t * min s t`. -/
lemma map_linear_comb_BM (I : Finset ℝ≥0) (c : ℝ≥0 → ℝ) :
    ∃ v : ℝ≥0, (v : ℝ) = ∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s : ℝ) (t : ℝ) ∧
      P₀.map (fun ω => ∑ t ∈ I, c t * BM t ω) = gaussianReal 0 v := by
  classical
  set M : ℕ := I.sup (fun t => Nat.floor (t : ℝ) + 1)
  have hM : ∀ t ∈ I, (t : ℝ) ≤ M := by
    intro t ht
    have h1 : (t : ℝ) < (Nat.floor (t : ℝ) + 1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t : ℝ)
    have h2 : Nat.floor (t : ℝ) + 1 ≤ M := Finset.le_sup (f := fun u : ℝ≥0 => Nat.floor (u : ℝ) + 1) ht
    exact h1.le.trans (by exact_mod_cast h2)
  set Z : Ω₀ → ℝ := fun ω => ∑ t ∈ I, c t * BM t ω
  set ZN : ℕ → Ω₀ → ℝ := fun N ω => ∑ t ∈ I, c t * BMPartial M N t ω
  set vN : ℕ → ℝ := fun N =>
    ∑ idx ∈ usedIdx M N, (∑ t ∈ I, c t * bmCoeff t idx) ^ 2
  set vReal : ℝ := ∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s : ℝ) (t : ℝ)
  have hZN_law : ∀ N : ℕ, P₀.map (ZN N) =
      gaussianReal 0 (NNReal.mk (vN N) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) := by
    intro N
    have hfun : ZN N = fun ω => ∑ idx ∈ usedIdx M N, (∑ t ∈ I, c t * bmCoeff t idx) * ω idx := by
      ext ω
      simp only [ZN, BMPartial_eq_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hfun]
    exact map_linear_comb (usedIdx M N) (fun idx => ∑ t ∈ I, c t * bmCoeff t idx)
  have hvN_eq : ∀ N : ℕ, vN N = ∑ s ∈ I, ∑ t ∈ I, c s * c t *
      ∑ m ∈ Finset.range M,
        (clampBlock m s * clampBlock m t +
          ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
            schauder n k (clampBlock m s) * schauder n k (clampBlock m t)) := by
    intro N
    calc vN N
        = ∑ idx ∈ usedIdx M N, ∑ s ∈ I, ∑ t ∈ I, (c s * bmCoeff s idx) * (c t * bmCoeff t idx) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ s ∈ I, ∑ idx ∈ usedIdx M N, ∑ t ∈ I, (c s * bmCoeff s idx) * (c t * bmCoeff t idx) :=
          Finset.sum_comm
      _ = ∑ s ∈ I, ∑ t ∈ I, ∑ idx ∈ usedIdx M N, (c s * bmCoeff s idx) * (c t * bmCoeff t idx) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s ∈ I, ∑ t ∈ I, c s * c t * ∑ idx ∈ usedIdx M N, bmCoeff s idx * bmCoeff t idx := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [sum_bmCoeff_mul]
  have hvN_tendsto : Tendsto vN atTop (𝓝 vReal) := by
    change Tendsto (fun N => vN N) atTop (𝓝 vReal)
    simp_rw [hvN_eq]
    refine tendsto_finsetSum I fun s hs => tendsto_finsetSum I fun t ht => ?_
    have hmin_eq : min (s : ℝ) (t : ℝ) = ∑ m ∈ Finset.range M, min (clampBlock m s) (clampBlock m t) := by
      have hmin_le : ((min s t : ℝ≥0) : ℝ) ≤ M :=
        (NNReal.coe_min s t ▸ min_le_left (s : ℝ) (t : ℝ)).trans (hM s hs)
      calc min (s : ℝ) (t : ℝ) = ((min s t : ℝ≥0) : ℝ) := (NNReal.coe_min s t).symm
        _ = ∑ m ∈ Finset.range M, clampBlock m (min s t) := (sum_clampBlock hmin_le).symm
        _ = ∑ m ∈ Finset.range M, min (clampBlock m s) (clampBlock m t) :=
            Finset.sum_congr rfl fun m _ => (min_clampBlock m s t).symm
    rw [hmin_eq]
    refine tendsto_const_nhds.mul (tendsto_finsetSum (Finset.range M) fun m _ => ?_)
    exact tendsto_schauder_parseval (clampBlock_nonneg m s) (clampBlock_le_one m s)
      (clampBlock_nonneg m t) (clampBlock_le_one m t)
  have hv_nonneg : 0 ≤ vReal :=
    ge_of_tendsto' hvN_tendsto fun N => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set vNN : ℝ≥0 := NNReal.mk vReal hv_nonneg
  refine ⟨vNN, rfl, ?_⟩
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum I fun t _ => measurable_const.mul (measurable_BM t)
  have hZN_meas : ∀ N, Measurable (ZN N) := fun N =>
    Finset.measurable_sum I fun t _ =>
      measurable_const.mul (Finset.measurable_sum _ fun m _ => measurable_blockPartial m N _)
  have : IsProbabilityMeasure (P₀.map Z) := Measure.isProbabilityMeasure_map hZ_meas.aemeasurable
  apply Measure.ext_of_charFun
  ext u
  have hchar_ZN : ∀ N, charFun (P₀.map (ZN N)) u =
      Complex.exp (-((vN N : ℂ) * (u : ℂ) ^ 2 / 2)) := by
    intro N
    rw [hZN_law N, charFun_gaussianReal]
    simp
  have hchar_tendsto_rhs : Tendsto (fun N => charFun (P₀.map (ZN N)) u) atTop
      (𝓝 (charFun (gaussianReal 0 vNN) u)) := by
    simp_rw [hchar_ZN, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hcont : Continuous (fun x : ℝ => Complex.exp (-((x : ℂ) * (u : ℂ) ^ 2 / 2))) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hvN_tendsto
  have hchar_eq_int : ∀ N, charFun (P₀.map (ZN N)) u =
      ∫ ω, Complex.exp ((u : ℂ) * (ZN N ω : ℂ) * Complex.I) ∂P₀ := by
    intro N
    rw [charFun_apply_real, integral_map (hZN_meas N).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  have hchar_Z_int : charFun (P₀.map Z) u =
      ∫ ω, Complex.exp ((u : ℂ) * (Z ω : ℂ) * Complex.I) ∂P₀ := by
    rw [charFun_apply_real, integral_map hZ_meas.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  have hchar_tendsto_lhs : Tendsto (fun N => charFun (P₀.map (ZN N)) u) atTop
      (𝓝 (charFun (P₀.map Z) u)) := by
    simp_rw [hchar_eq_int]
    rw [hchar_Z_int]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      have hmeas : Measurable (fun ω => Complex.exp ((u : ℂ) * (ZN N ω : ℂ) * Complex.I)) :=
        Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hZN_meas N))).mul
            measurable_const)
      exact hmeas.aestronglyMeasurable
    · intro N
      refine ae_of_all P₀ fun ω => ?_
      have hnorm : ‖Complex.exp ((u : ℂ) * (ZN N ω : ℂ) * Complex.I)‖ = 1 := by
        rw [show (u : ℂ) * (ZN N ω : ℂ) * Complex.I = ((u * ZN N ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (u * ZN N ω)
      rw [hnorm]
    · filter_upwards [ae_goodAll] with ω hω
      have hZ_tend : Tendsto (fun N => ZN N ω) atTop (𝓝 (Z ω)) := by
        refine tendsto_finsetSum I fun t ht => ?_
        rw [BM_eq_sum_of_le (hM t ht) ω]
        exact tendsto_const_nhds.mul
          (tendsto_finsetSum (Finset.range M) fun m _ => tendsto_blockPartial m _ hω)
      have hcont : Continuous (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) := by
        fun_prop
      exact hcont.continuousAt.tendsto.comp hZ_tend
  exact tendsto_nhds_unique hchar_tendsto_lhs hchar_tendsto_rhs

lemma isGaussianProcess_BM : IsGaussianProcess BM P₀ where
  hasGaussianLaw I := by
    constructor
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    classical
    let c : ℝ≥0 → ℝ := fun t => if h : t ∈ I then L (Pi.single ⟨t, h⟩ 1) else 0
    have hL_eq : ∀ f : I → ℝ, L f = ∑ i : I, f i * L (Pi.single i 1) := by
      intro f
      have hf : f = ∑ i : I, f i • Pi.single i (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_ite_eq Finset.univ j f, if_pos (Finset.mem_univ j)]
      conv_lhs => rw [hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    have hcomp_eq : (L ∘ fun ω => I.restrict (BM · ω)) = fun ω => ∑ t ∈ I, c t * BM t ω := by
      ext ω
      rw [Function.comp_apply, hL_eq]
      rw [← Finset.sum_attach I (fun t => c t * BM t ω)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.restrict_def, c, dif_pos i.2, mul_comm]
    have hm_res : Measurable (fun ω : Ω₀ => I.restrict (BM · ω)) :=
      measurable_pi_lambda _ fun i => measurable_BM i.1
    obtain ⟨v, _, hv⟩ := map_linear_comb_BM I c
    refine ⟨0, v, ?_⟩
    rw [Measure.map_map L.continuous.measurable hm_res, hcomp_eq, hv]

lemma map_BM_eval (t : ℝ≥0) : P₀.map (BM t) = gaussianReal 0 t := by
  obtain ⟨v, hv, hmap⟩ := map_linear_comb_BM {t} (fun _ => 1)
  have hvt : v = t := by
    ext
    simpa using hv
  have hfun : (fun ω => ∑ u ∈ ({t} : Finset ℝ≥0), (1 : ℝ) * BM u ω) = BM t := by
    ext ω; simp
  rwa [hfun, hvt] at hmap

lemma map_BM_sub {s t : ℝ≥0} (hst : s ≤ t) :
    P₀.map (fun ω => BM t ω - BM s ω) = gaussianReal 0 (t - s) := by
  by_cases heq : s = t
  · subst heq
    simp only [sub_self, tsub_self, gaussianReal_zero_var]
    rw [Measure.map_const]
    simp
  · classical
    let c : ℝ≥0 → ℝ := fun u => if u = t then 1 else -1
    obtain ⟨v, hv, hmap⟩ := map_linear_comb_BM {s, t} c
    have hfun : (fun ω => ∑ u ∈ ({s, t} : Finset ℝ≥0), c u * BM u ω) =
        fun ω => BM t ω - BM s ω := by
      ext ω
      rw [Finset.sum_pair heq]
      simp [c, heq]
      ring
    have hvt : v = t - s := by
      have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
      ext
      rw [hv, Finset.sum_pair heq, Finset.sum_pair heq, Finset.sum_pair heq]
      simp only [c, heq, ↓reduceIte, min_self, min_eq_left hst', min_eq_right hst',
        NNReal.coe_sub hst]
      ring
    rwa [hfun, hvt] at hmap

lemma isPreBrownianReal_BM : IsPreBrownianReal BM P₀ := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance isGaussianProcess_BM ?_ ?_
  · intro t
    have h1 : ∫ ω, BM t ω ∂P₀ = ∫ x, x ∂(P₀.map (BM t)) :=
      (integral_map (measurable_BM t).aemeasurable aestronglyMeasurable_id).symm
    rw [h1, map_BM_eval t, integral_id_gaussianReal]
  · intro s t hst
    have hs_mem : MemLp (BM s) 2 P₀ := (isGaussianProcess_BM.hasGaussianLaw_eval s).memLp_two
    have ht_mem : MemLp (BM t) 2 P₀ := (isGaussianProcess_BM.hasGaussianLaw_eval t).memLp_two
    have hvar_s : Var[BM s; P₀] = (s : ℝ) := by
      rw [← variance_id_map (measurable_BM s).aemeasurable, map_BM_eval s, variance_id_gaussianReal]
    have hvar_t : Var[BM t; P₀] = (t : ℝ) := by
      rw [← variance_id_map (measurable_BM t).aemeasurable, map_BM_eval t, variance_id_gaussianReal]
    have hvar_sub : Var[BM t - BM s; P₀] = (t : ℝ) - (s : ℝ) := by
      rw [← variance_id_map ((measurable_BM t).sub (measurable_BM s)).aemeasurable,
        show (BM t - BM s) = fun ω => BM t ω - BM s ω from rfl,
        map_BM_sub hst, variance_id_gaussianReal, NNReal.coe_sub hst]
    have hexp := variance_sub ht_mem hs_mem
    rw [hvar_sub, hvar_t, hvar_s, covariance_comm] at hexp
    linarith

/-! ### 6. Counterexample to `mo-285378` -/

/-- Uniform probability measure on `(2, 3)`. -/
noncomputable def μX : Measure ℝ := volume.restrict (Ioo (2 : ℝ) 3)

instance : IsProbabilityMeasure μX := by
  constructor
  simp [μX, Real.volume_Ioo]
  norm_num

/-- Product probability space carrying independent Brownian motion `W'` and `x' ~ Unif(2, 3)`. -/
abbrev Ω' : Type := Ω₀ × ℝ

noncomputable def P' : Measure Ω' := P₀.prod μX

instance : IsProbabilityMeasure P' := by
  unfold P'; infer_instance

noncomputable def W' (t : ℝ≥0) (p : Ω') : ℝ := BM t p.1

def x' (p : Ω') : ℝ := p.2

noncomputable def m0' : ℝ → ℝ := Set.indicator (Ioo (2 : ℝ) 3) (fun _ => 1)

def m' : ℝ → ℝ → ℝ := fun _ _ => -1

lemma isPreBrownianReal_W' : IsPreBrownianReal W' P' where
  hasLaw I := by
    have hmp : MeasurePreserving Prod.fst P' P₀ := measurePreserving_fst
    exact (isPreBrownianReal_BM.hasLaw I).comp hmp.hasLaw

lemma exitTime_eq_zero_of_gt_one (ω : Ω₀) {r : ℝ} (hr : 1 < r) :
    exitTime 0 1 W' x' (ω, r) = 0 := by
  have hcont : Continuous (fun s : ℝ≥0 => X 0 1 W' x' s (ω, r)) := by
    unfold X W' x'
    exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul (continuous_BM ω))
  have h0 : 1 < X 0 1 W' x' 0 (ω, r) := by
    simp [X, W', x', BM_zero, hr]
  have hopen : IsOpen {s : ℝ≥0 | 1 < X 0 1 W' x' s (ω, r)} := isOpen_lt continuous_const hcont
  have hnhds : {s : ℝ≥0 | 1 < X 0 1 W' x' s (ω, r)} ∈ 𝓝 (0 : ℝ≥0) := hopen.mem_nhds h0
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  apply le_antisymm _ (show (0 : ℝ≥0∞) ≤ _ from bot_le)
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  by_cases hδ_top : δ = ⊤
  · rw [hδ_top]; exact le_top
  lift δ to ℝ≥0 using hδ_top
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (show (0 : ℝ≥0) < δ from by exact_mod_cast hδ)
  set sR : ℝ := min (ε / 2) (δ : ℝ)
  have hsR_pos : 0 < sR := lt_min (half_pos hε) hδ_pos
  set s : ℝ≥0 := ⟨sR, hsR_pos.le⟩
  have hs_pos : 0 < s := by exact_mod_cast hsR_pos
  have hs_mem : s ∈ Metric.ball (0 : ℝ≥0) ε := by
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hgt : 1 < X 0 1 W' x' s (ω, r) := hball hs_mem
  have hnot : X 0 1 W' x' s (ω, r) ∉ Ioo (0 : ℝ) 1 := fun h => not_lt_of_gt hgt h.2
  have hle : exitTime 0 1 W' x' (ω, r) ≤ (s : ℝ≥0∞) :=
    iInf_le (fun u : {u : ℝ≥0 // 0 < u ∧ X 0 1 W' x' u (ω, r) ∉ Ioo (0 : ℝ) 1} =>
      ((u.1 : ℝ≥0) : ℝ≥0∞)) ⟨s, hs_pos, hnot⟩
  refine hle.trans ?_
  exact_mod_cast (min_le_right (ε / 2) (δ : ℝ))

lemma disproof_aux (h : type_of% @OMA.S_mo_285378.main) : False := by
  have hspec := h 0 1 (by norm_num) Ω' P' inferInstance W' x' m0' m'
    (fun t => (measurable_BM t).comp measurable_fst)
    measurable_snd
    (fun p => continuous_BM p.1)
    (fun p => BM_zero p.1)
    (fun s t hst => by
      have hl := isPreBrownianReal_W'.hasLaw_sub t s
      have hnd : nndist (t : ℝ) (s : ℝ) = t - s := by
        ext
        rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)),
          NNReal.coe_sub hst]
      simpa [Pi.sub_def, hnd] using hl.map_eq)
    (fun s t hst => by
      have hshift := isPreBrownianReal_W'.indepFun_shift s
      have heval : IndepFun (fun p => W' t p - W' s p) (fun p (u : Set.Iic s) => W' u.1 p) P' := by
        have hcomp := hshift.comp (measurable_pi_apply (t - s)) measurable_id
        convert hcomp using 1
        · ext p
          simp [Function.comp_apply, add_tsub_cancel_of_le hst]
        · rfl
      rw [IndepFun_iff_Indep] at heval
      convert heval using 1
      change (⨆ u ≤ s, MeasurableSpace.comap (W' u) inferInstance) =
        MeasurableSpace.comap (fun p (u : Set.Iic s) => W' u.1 p) MeasurableSpace.pi
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      simp_rw [MeasurableSpace.comap_comp]
      rw [iSup_subtype']
      rfl)
    (by
      have hind : Indep (MeasurableSpace.comap x' inferInstance)
          (MeasurableSpace.comap Prod.fst inferInstance) P' := by
        rw [Indep_iff]
        rintro _ _ ⟨t₂, ht₂, rfl⟩ ⟨t₁, ht₁, rfl⟩
        have h1 : x' ⁻¹' t₂ = (Set.univ : Set Ω₀) ×ˢ t₂ := by ext ⟨a, b⟩; simp [x']
        have h2 : (Prod.fst : Ω' → Ω₀) ⁻¹' t₁ = t₁ ×ˢ (Set.univ : Set ℝ) := by ext ⟨a, b⟩; simp
        have h12 : ((Set.univ : Set Ω₀) ×ˢ t₂) ∩ (t₁ ×ˢ (Set.univ : Set ℝ)) = t₁ ×ˢ t₂ := by
          ext ⟨a, b⟩; simp [and_comm]
        simp [h1, h2, h12, P', Measure.prod_prod, mul_comm]
      refine indep_of_indep_of_le_right hind ?_
      refine iSup_le fun u => ?_
      change MeasurableSpace.comap (BM u ∘ Prod.fst) inferInstance ≤
        MeasurableSpace.comap Prod.fst inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_BM u).comap_le)
    (measurable_const.indicator measurableSet_Ioo)
    (by
      refine ContinuousOn.congr (f := fun _ : ℝ => (0 : ℝ)) continuousOn_const ?_
      intro y hy
      simp [m0', Set.indicator_of_notMem (show y ∉ Ioo (2 : ℝ) 3 from fun h2 => by linarith [hy.2, h2.1])])
    (by
      have hmap : P'.map x' = μX := by
        change (P₀.prod μX).map Prod.snd = μX
        simp [Measure.map_snd_prod]
      rw [hmap, μX]
      have hdens : (fun y : ℝ => ENNReal.ofReal (m0' y)) =
          Set.indicator (Ioo (2 : ℝ) 3) (1 : ℝ → ℝ≥0∞) := by
        ext y
        by_cases hy : y ∈ Ioo (2 : ℝ) 3 <;> simp [m0', hy]
      rw [hdens, withDensity_indicator measurableSet_Ioo, withDensity_one])
    (by
      change ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (-1 : ℝ)) _
      exact contDiffOn_const)
    (fun t _ A _ hA => by
      have hrhs : ∫⁻ y in A, ENNReal.ofReal (m' t y) = 0 := by
        simp [m']
      rw [hrhs]
      have hsub : (Y 0 1 W' x' t) ⁻¹' A ⊆ (Set.univ ×ˢ Ioo (2 : ℝ) 3)ᶜ := by
        intro p hp hmem
        have hr : p.2 ∈ Ioo (2 : ℝ) 3 := hmem.2
        have hex : exitTime 0 1 W' x' p = 0 := exitTime_eq_zero_of_gt_one p.1 (by linarith [hr.1])
        have hY : Y 0 1 W' x' t p = p.2 := by
          simp [Y, hex, X, W', x', BM_zero]
        have hpA : p.2 ∈ A := by rwa [Set.mem_preimage, hY] at hp
        have hlt : p.2 < 1 := (hA hpA).2
        linarith [hr.1]
      have hnull : P' (Set.univ ×ˢ Ioo (2 : ℝ) 3)ᶜ = 0 := by
        rw [measure_compl (MeasurableSet.univ.prod measurableSet_Ioo) (measure_ne_top P' _),
          measure_univ]
        have hval : P' (Set.univ ×ˢ Ioo (2 : ℝ) 3) = 1 := by
          simp [P', Measure.prod_prod, μX, Real.volume_Ioo]
          norm_num
        rw [hval, tsub_self]
      exact measure_mono_null hsub hnull)
  have h0 := hspec.2.1 (1 / 2) (by norm_num) (by norm_num)
  have hm0 : m0' (1 / 2) = 0 := by
    apply Set.indicator_of_notMem
    intro hmem
    linarith [hmem.1]
  simp only [m', hm0] at h0
  norm_num at h0

end OMA.P_mo_285378

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285378.main) := fun h =>
  OMA.P_mo_285378.disproof_aux h
