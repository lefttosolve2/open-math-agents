import OMAStatements.S_mse_782072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_782072.main := by
  intro x y
  have := abs_add_le x (-y)
  simpa [abs_neg, sub_eq_add_neg] using this
