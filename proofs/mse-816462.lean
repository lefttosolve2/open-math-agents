import OMAStatements.S_mse_816462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_816462.main := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have hs : 2 < Real.sqrt 5 := by nlinarith
  have hq : 161 - 72 * Real.sqrt 5 = (Real.sqrt 5 - 2) ^ 4 := by
    linear_combination (-(Real.sqrt 5 ^ 2 - 8 * Real.sqrt 5 + 29)) * h5
  rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Real.sqrt 5 - 2)]
  norm_num
