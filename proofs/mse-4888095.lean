import OMAStatements.S_mse_4888095
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4888095.main := by
  intro x y h
  have := abs_sub_abs_le_abs_sub x y
  linarith
