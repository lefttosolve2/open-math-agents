import OMAStatements.S_mse_581726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_581726.main := by
  intro k n h
  have key : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left
      have e : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [e]
      omega
    · right
      have e : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
      rw [e]
      omega
  omega
