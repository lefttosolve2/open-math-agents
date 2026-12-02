import OMAStatements.S_mse_596864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_596864.main := by
  intro x y
  linarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
