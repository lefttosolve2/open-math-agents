import OMAStatements.S_mse_4714376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4714376.main := by
  have hs5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have hs : (2.2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hl : Real.logb 2 3 < 8 / 5 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    have h : ((2 : ℝ) ^ ((8 : ℝ) / 5)) ^ (5 : ℕ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (8 : ℝ) / 5 * ((5 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hc
    push_neg at hc
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((8 : ℝ) / 5) := by positivity
    have h1 := pow_le_pow_left₀ h0 hc 5
    rw [h] at h1
    norm_num at h1
  linarith
