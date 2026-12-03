import OMAStatements.S_mse_1487501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1487501.main := by
  intro x y
  nlinarith [sq_nonneg (x - 2 * y), sq_nonneg x, sq_nonneg y]
