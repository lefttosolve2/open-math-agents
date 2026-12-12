import OMAStatements.S_mse_4744852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4744852.main := by
  intro a b ha hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a - 3 * b)) (by positivity : (0 : ℝ) ≤ 27 * a ^ 2 + 14 * a * b + 3 * b ^ 2)]
