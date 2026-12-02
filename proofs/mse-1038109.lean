import OMAStatements.S_mse_1038109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1038109.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨3 ^ k, by rw [Nat.add_sub_cancel]; ring⟩
