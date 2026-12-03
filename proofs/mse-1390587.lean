import OMAStatements.S_mse_1390587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1390587.main := by
  intro x h
  nlinarith [sq_nonneg (x ^ 2 + x / 2), sq_nonneg (x + 2 / 3)]
