import OMAStatements.S_mse_541963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_541963.main := by
  rintro m ⟨k, rfl⟩
  exact ⟨3 * k ^ 2 + 2 * k, by ring⟩
