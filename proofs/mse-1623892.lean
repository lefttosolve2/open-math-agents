import OMAStatements.S_mse_1623892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1623892.main := by
  intro x hx
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, pow_add]
  exact ⟨3 ^ k, by ring⟩
