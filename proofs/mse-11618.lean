import OMAStatements.S_mse_11618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_11618.main := by
  intro a b n
  have h := geom_sum₂_mul a b n
  linear_combination (-1 : ℝ) * h
