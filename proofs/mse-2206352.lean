import OMAStatements.S_mse_2206352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2206352.main := by
  rintro α β P ⟨y, h⟩ x
  exact ⟨y, h x⟩
