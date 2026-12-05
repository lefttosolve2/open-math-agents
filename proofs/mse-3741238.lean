import OMAStatements.S_mse_3741238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3741238.main := by
  intro a b c d
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination ((b : ℝ) * d) * h
