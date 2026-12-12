import OMAStatements.S_mse_2741126
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2741126.main := by
  intro x hx0 hx1
  rcases hx0.eq_or_lt with h | h
  · rw [← h]
    norm_num
  have hs := Real.sin_gt_sub_cube h
  have hsle := Real.sin_le h.le
  have hpy := Real.sin_sq_add_cos_sq x
  have hc2 : 0 ≤ Real.cos x ^ 2 := sq_nonneg _
  have hc21 : Real.cos x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin x)]
  have h10 : Real.cos x ^ 10 ≤ (Real.cos x ^ 2) ^ 2 := by
    rw [show Real.cos x ^ 10 = (Real.cos x ^ 2) ^ 2 * (Real.cos x ^ 2) ^ 3 by ring]
    have : (Real.cos x ^ 2) ^ 3 ≤ 1 := pow_le_one₀ hc2 hc21
    nlinarith [sq_nonneg (Real.cos x ^ 2)]
  have hlow : 23 / 24 * x ≤ x - x ^ 3 / 6 := by
    nlinarith [mul_nonneg (mul_nonneg h.le (by linarith : (0 : ℝ) ≤ 1 / 2 - x)) (by linarith : (0 : ℝ) ≤ 1 / 2 + x)]
  have hs1 : 23 / 24 * x < Real.sin x := by linarith
  have hspos : 0 < Real.sin x := by linarith
  have hu_low : (23 / 24 * x) ^ 2 ≤ Real.sin x ^ 2 := pow_le_pow_left₀ (by linarith) hs1.le 2
  have hu_up : Real.sin x ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hspos.le (le_trans hsle hx1) 2
  have hc2e : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith
  rw [hc2e] at h10
  nlinarith [h10, hu_low, hu_up, mul_nonneg (sq_nonneg (Real.sin x)) (by nlinarith : (0 : ℝ) ≤ 1 / 4 - Real.sin x ^ 2), sq_nonneg x]
