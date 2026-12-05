import OMAStatements.S_mse_2328662
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2328662.main := by
  constructor
  · exact ⟨4, by norm_num⟩
  · rintro s ⟨x, rfl⟩
    linarith [le_abs_self (x - 1), neg_le_abs (x - 8), le_abs_self (x - 2), neg_le_abs (x - 7), le_abs_self (x - 3), neg_le_abs (x - 6), le_abs_self (x - 4), neg_le_abs (x - 5)]
