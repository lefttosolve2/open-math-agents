import OMAStatements.S_mse_665206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_665206.main := by
  intro x y
  nlinarith [sq_nonneg (x - y)]
