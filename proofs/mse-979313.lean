import OMAStatements.S_mse_979313
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_979313.main := by
  intro x y h
  nlinarith [sq_nonneg (x ^ 2 * y + x + 3)]
