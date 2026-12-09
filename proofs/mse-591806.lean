import OMAStatements.S_mse_591806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_591806.main := by
  intro n h
  rcases Int.even_or_odd n with he | ⟨k, rfl⟩
  · exact he
  · exact absurd ⟨k, by ring⟩ h
