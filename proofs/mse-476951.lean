import OMAStatements.S_mse_476951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_476951.main := by
  intro x
  have ht0 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  have ht3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h23 : (2 : ℝ) ^ ((2 : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h23]
  generalize (2 : ℝ) ^ ((1 : ℝ) / 3) = t at ht0 ht3 ⊢
  have ht1 : 1.259 < t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc)
      (by nlinarith [ht0, sq_nonneg t] : (0 : ℝ) ≤ t ^ 2 + 1.259 * t + 1.585081)]
  have ht2 : 1.585081 < t ^ 2 := by nlinarith
  have hs : 2.844081 < t + t ^ 2 := by linarith
  have hu : 8 < (t + t ^ 2) ^ 2 := by nlinarith
  constructor
  · intro h
    have hfac : (x - (2 + t ^ 2 + t)) * ((x - 2) ^ 2 + (t + t ^ 2) * (x - 2) + (t + t ^ 2) ^ 2 - 6) = 0 := by
      linear_combination h - (t ^ 3 + 3 * t ^ 2 + 3 * t + 3) * ht3
    have hpos : 0 < (x - 2) ^ 2 + (t + t ^ 2) * (x - 2) + (t + t ^ 2) ^ 2 - 6 := by
      nlinarith [sq_nonneg (x - 2 + (t + t ^ 2) / 2)]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · linarith
    · linarith
  · intro h
    rw [h]
    linear_combination (t ^ 3 + 3 * t ^ 2 + 3 * t + 3) * ht3
