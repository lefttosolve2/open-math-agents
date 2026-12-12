import OMAStatements.S_mse_4054130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4054130.main := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
