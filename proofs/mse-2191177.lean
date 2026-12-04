import OMAStatements.S_mse_2191177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2191177.main := by
  intro x y h
  have sq : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
    · left
      have e : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [e]
      exact Int.mul_emod_right 4 _
    · right
      have e : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      rw [e]
      omega
  have hx := sq x
  have hy := sq y
  omega
