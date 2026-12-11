import OMAStatements.S_mse_1981110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1981110.main := by
  intro x
  have h : 0 ≤ x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x + 24 := by nlinarith [sq_nonneg (x ^ 2 - 2 * x), sq_nonneg (x - 3 / 2)]
  exact (abs_of_nonneg h).symm
