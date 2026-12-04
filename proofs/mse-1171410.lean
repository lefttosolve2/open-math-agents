import OMAStatements.S_mse_1171410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1171410.main := by
  intro n h
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ⟨k ^ 2, by ring⟩
  · exfalso
    have e : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [e] at h
    omega
