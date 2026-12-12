import OMAStatements.S_mse_3921137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3921137.main := by
  intro a b c
  constructor
  · simp only [min_def, max_def]
    split_ifs <;> first | rfl | linarith
  · exact max_min_distrib_left a b c
