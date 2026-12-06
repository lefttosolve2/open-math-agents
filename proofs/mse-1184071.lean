import OMAStatements.S_mse_1184071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184071.main := by
  intro α
  have h := Real.sin_sq_add_cos_sq α
  linear_combination (Real.sin α ^ 2 - Real.cos α ^ 2 - 1) * h
