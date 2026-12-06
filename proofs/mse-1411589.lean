import OMAStatements.S_mse_1411589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1411589.main := by
  rw [Real.cos_arctan, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 4 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5) 4, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), one_div_div]
