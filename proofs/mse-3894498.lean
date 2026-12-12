import OMAStatements.S_mse_3894498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3894498.main := by
  intro n
  nlinarith [sq_nonneg n]
