import OMAStatements.S_mse_1839418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1839418.main := by
  have h1 : (10 : ℝ) ^ (-19.76 : ℝ) < (10 : ℝ) ^ (-19 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ (-19 : ℝ) = 1 / 10 ^ 19 := by
    rw [show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h2] at h1
  have h3 : (1 : ℝ) / 10 ^ 19 < 1 / (4 * 1976 ^ 3) - 1 / (16 * 1976 ^ 7) := by norm_num
  linarith
