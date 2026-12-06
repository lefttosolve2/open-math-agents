import OMAStatements.S_mse_1909974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1909974.main := by
  rintro a b (rfl | rfl)
  · exact ⟨a ^ 2 + a + 1, by ring⟩
  · exact ⟨b ^ 2 + b + 1, by ring⟩
