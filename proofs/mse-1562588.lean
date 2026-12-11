import OMAStatements.S_mse_1562588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1562588.main := by
  have h1 : (5 : ℝ) / 2 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ ((5 : ℝ) / 2) < (2 : ℝ) ^ Real.sqrt 7 :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
  have h3 : ((2 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = 32 := by
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h4 : 0 < (2 : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith
