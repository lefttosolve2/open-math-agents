import OMAStatements.S_mse_3735042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3735042.main := by
  intro a b ha hb
  have hq : (0 : ℝ) ≤ a ^ 2 + 4 * a * b + b ^ 2 := by nlinarith [mul_pos ha hb, sq_nonneg a, sq_nonneg b]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) hq]
