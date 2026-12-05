import OMAStatements.S_mse_172607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_172607.main := by
  intro r A
  linear_combination (r ^ 2 * (Real.sin A ^ 2 + 1)) * Real.sin_sq_add_cos_sq A
