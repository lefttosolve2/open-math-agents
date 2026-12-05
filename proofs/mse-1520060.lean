import OMAStatements.S_mse_1520060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1520060.main := by
  intro n h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n = 6 * k + 3 := ⟨n / 6, by unfold Int.ModEq at h; omega⟩
  subst hk
  exact ⟨k ^ 2 + k + 1, by ring⟩
