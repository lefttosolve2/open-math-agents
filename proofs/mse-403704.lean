import OMAStatements.S_mse_403704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403704.main := by
  intro x
  exact Real.abs_sin_le_abs
