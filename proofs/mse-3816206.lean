import OMAStatements.S_mse_3816206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3816206.main := by
  intro x
  exact (by nlinarith [sq_nonneg (x ^ 4 - x / 2), sq_nonneg (x - 2 / 3)] : (0 : ℝ) < x ^ 8 - x ^ 5 + x ^ 2 - x + 1).ne'
