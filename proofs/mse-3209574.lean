import OMAStatements.S_mse_3209574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3209574.main := by
  intro x y
  nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
