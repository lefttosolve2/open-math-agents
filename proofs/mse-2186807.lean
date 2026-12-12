import OMAStatements.S_mse_2186807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2186807.main := by
  intro a ha
  apply tendstoUniformlyOn_tsum_nat ha
  intro n x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
