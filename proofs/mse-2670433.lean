import OMAStatements.S_mse_2670433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2670433.main := by
  intro x
  nlinarith [sq_nonneg (x ^ 2 - x / 2), sq_nonneg (x - 2 / 3)]
