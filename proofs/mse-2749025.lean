import OMAStatements.S_mse_2749025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2749025.main := by
  intro n hn ⟨x, y, hxy⟩
  have h : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    intro t
    rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
  have hx := h x
  have hy := h y
  subst hxy
  omega
