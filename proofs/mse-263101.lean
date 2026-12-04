import OMAStatements.S_mse_263101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_263101.main := by
  rintro n ⟨k, rfl⟩
  exact ⟨k + 1, k, by ring⟩
