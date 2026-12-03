import OMAStatements.S_mse_193275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_193275.main := by
  intro x y
  nlinarith [sq_nonneg (x + 5 / 2 * y), sq_nonneg y]
