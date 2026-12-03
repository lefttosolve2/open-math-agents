import OMAStatements.S_mse_772102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_772102.main := by
  intro x hx
  exact Real.log_le_sub_one_of_pos hx
