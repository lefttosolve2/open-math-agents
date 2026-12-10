import OMAStatements.S_mse_1050661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1050661.main := by
  intro x
  exact Real.hasSum_cosh x
