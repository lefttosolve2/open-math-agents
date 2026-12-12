import OMAStatements.S_mse_2095390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2095390.main := by
  intro x y h
  have hy : y = 1 - x := by linarith
  subst hy
  nlinarith [sq_nonneg (2 * x - 1), sq_nonneg ((2 * x - 1) ^ 2)]
