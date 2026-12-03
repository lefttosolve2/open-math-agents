import OMAStatements.S_mse_1186619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1186619.main := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := Real.sqrt_nonneg 3
  have e : (48 * Real.sqrt 3 + 80 : ℝ) = (2 + 2 * Real.sqrt 3) ^ (3 : ℕ) := by
    linear_combination (-(8 * Real.sqrt 3 + 24)) * h3
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
