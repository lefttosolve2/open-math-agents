import OMAStatements.S_mse_65724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_65724.main := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
