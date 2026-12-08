import OMAStatements.S_mo_194409

open scoped BigOperators

namespace MagicalExamples

lemma sum_zero {w : ℂ} {k : ℕ} (hw : w ^ k = 1) (hne : w ≠ 1) :
    ∑ i ∈ Finset.range k, w ^ i = 0 := by
  have h := geom_sum_mul w k
  rw [hw, sub_self, mul_eq_zero] at h
  exact h.resolve_right (sub_ne_zero.mpr hne)

lemma unit {w : ℂ} {k : ℕ} (hk : 0 < k) (hw : w ^ k = 1) :
    w * (starRingEnd ℂ) w = 1 := by
  have h : Complex.normSq w ^ k = (1 : ℝ) := by rw [← map_pow, hw, map_one]
  have h₁ := (pow_left_inj₀ (Complex.normSq_nonneg w) zero_le_one hk.ne').mp
    (h.trans (one_pow k).symm)
  rw [Complex.mul_conj, h₁, Complex.ofReal_one]

lemma shifted_conj {w : ℂ} (hu : w * (starRingEnd ℂ) w = 1)
    {i m : ℕ} (h : i ≤ m) : w ^ m * (starRingEnd ℂ) (w ^ i) = w ^ (m - i) := by
  rw [map_pow]
  calc
    _ = w ^ (m - i + i) * ((starRingEnd ℂ) w) ^ i := by rw [Nat.sub_add_cancel h]
    _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]

lemma norm_from {w z : ℂ} {m n : ℕ} (hw : w ≠ 0)
    (h : w ^ m * ((starRingEnd ℂ) z * z) = w ^ m * (n : ℂ)) :
    ‖z‖ ^ 2 = (n : ℝ) := by
  have he := mul_left_cancel₀ (pow_ne_zero m hw) h
  rw [← Complex.normSq_eq_conj_mul_self] at he
  simpa only [Complex.ofReal_re, Complex.natCast_re, Complex.sq_norm] using congrArg Complex.re he

lemma seven (w : ℂ) (hw : w ^ 7 = 1) : ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h : w = 1
  · subst w
    exact ⟨9, by norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]⟩
  have hnz : w ≠ 0 := by intro hz; simp [hz] at hw
  have hu := unit (by decide : 0 < 7) hw
  have h3 : w ^ 3 * (starRingEnd ℂ) (w ^ 3) = 1 := by
    simpa using shifted_conj hu (show 3 ≤ 3 by decide)
  have h1 : w ^ 3 * (starRingEnd ℂ) w = w ^ 2 := by
    simpa only [pow_one] using shifted_conj hu (show 1 ≤ 3 by decide)
  have hc : w ^ 3 * (starRingEnd ℂ) (w ^ 3 + w + 1) = 1 + w ^ 2 + w ^ 3 := by
    simp only [map_add, map_one, mul_add, h3, h1, mul_one]
  have hs := sum_zero hw h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hs
  refine ⟨2, norm_from (m := 3) hnz ?_⟩
  rw [← mul_assoc, hc]
  linear_combination hs

lemma thirteen (w : ℂ) (hw : w ^ 13 = 1) :
    ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h : w = 1
  · subst w
    exact ⟨16, by norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]⟩
  have hnz : w ≠ 0 := by intro hz; simp [hz] at hw
  have hu := unit (by decide : 0 < 13) hw
  have h6 : w ^ 6 * (starRingEnd ℂ) (w ^ 6) = 1 := by
    simpa using shifted_conj hu (show 6 ≤ 6 by decide)
  have h5 : w ^ 6 * (starRingEnd ℂ) (w ^ 5) = w := by
    simpa using shifted_conj hu (show 5 ≤ 6 by decide)
  have h2 : w ^ 6 * (starRingEnd ℂ) (w ^ 2) = w ^ 4 :=
    shifted_conj hu (show 2 ≤ 6 by decide)
  have hc : w ^ 6 * (starRingEnd ℂ) (w ^ 6 + w ^ 5 + w ^ 2 + 1) = 1 + w + w ^ 4 + w ^ 6 := by
    simp only [map_add, map_one, mul_add, h6, h5, h2, mul_one]
  have hs := sum_zero hw h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hs
  refine ⟨3, norm_from (m := 6) hnz ?_⟩
  rw [← mul_assoc, hc]
  linear_combination hs

end MagicalExamples

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  exact ⟨MagicalExamples.seven, MagicalExamples.thirteen⟩