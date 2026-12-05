import OMAStatements.S_mse_100506
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_100506.main := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨2 ^ k, 0, by ring⟩
  · exact ⟨2 ^ k, 2 ^ k, by ring⟩
