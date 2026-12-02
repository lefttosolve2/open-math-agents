import OMAStatements.S_mse_909301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_909301.main := by
  intro x h
  have := Real.add_one_le_exp x
  linarith
