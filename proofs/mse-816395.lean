import OMAStatements.S_mse_816395
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_816395.main := by
  intro x y hy
  have h : 0 < y ^ 2 := by positivity
  nlinarith
