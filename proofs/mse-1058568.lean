import OMAStatements.S_mse_1058568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1058568.main := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨2 ^ m, 2 * 2 ^ m, by positivity, by positivity, by ring⟩
  · exact ⟨2 ^ m, 3 * 2 ^ m, by positivity, by positivity, by ring⟩
