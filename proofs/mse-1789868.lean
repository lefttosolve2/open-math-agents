import OMAStatements.S_mse_1789868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1789868.main := by
  intro x y h
  have hy : y = 2 - x := by linarith
  subst hy
  nlinarith [sq_nonneg (x * (2 - x) - 1)]
