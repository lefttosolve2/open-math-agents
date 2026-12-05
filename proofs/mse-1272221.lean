import OMAStatements.S_mse_1272221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1272221.main := by
  rintro a n ⟨c, rfl⟩
  exact ⟨c ^ 2, by ring⟩
