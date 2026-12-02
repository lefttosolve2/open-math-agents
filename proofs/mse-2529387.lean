import OMAStatements.S_mse_2529387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2529387.main := by
  rintro a b ⟨k, rfl⟩ h
  by_contra hb
  rw [Int.not_odd_iff_even] at hb
  obtain ⟨m, rfl⟩ := hb
  exact h ⟨k ^ 2 * m, by ring⟩
