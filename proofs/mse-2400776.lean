import OMAStatements.S_mse_2400776
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2400776.main := by
  have hs : (11 : ℝ) / 5 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h1 : (2 : ℝ) ^ ((16 : ℝ) / 5) < 2 ^ (1 + Real.sqrt 5) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have e : ((2 : ℝ) ^ ((16 : ℝ) / 5)) ^ (5 : ℕ) = 2 ^ (16 : ℕ) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
    norm_num
  have h2 : (9 : ℝ) < 2 ^ ((16 : ℝ) / 5) := by
    by_contra hc
    push_neg at hc
    have h5 := pow_le_pow_left₀ (by positivity) hc 5
    rw [e] at h5
    norm_num at h5
  exact ne_of_gt (h2.trans h1)
