import OMAStatements.S_mse_3571703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3571703.main := by
  intro x h
  nlinarith [sq_nonneg (x ^ 2 - 2 / 5), sq_nonneg (x - 5 / 8)]
