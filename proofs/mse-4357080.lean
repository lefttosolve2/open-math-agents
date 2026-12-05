import OMAStatements.S_mse_4357080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4357080.main := by
  intro x y
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
