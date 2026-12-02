import OMAStatements.S_mse_1035605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1035605.main := by
  intro x h _
  exact Real.sin_le h
