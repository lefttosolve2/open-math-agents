import OMAStatements.S_mse_3786757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3786757.main := by
  intro x h
  nlinarith [sq_nonneg (x ^ 2 - 1 / 2), sq_nonneg (x + 1 / 2)]
