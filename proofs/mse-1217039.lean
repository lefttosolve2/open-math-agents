import OMAStatements.S_mse_1217039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1217039.main := by
  intro θ
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * h
