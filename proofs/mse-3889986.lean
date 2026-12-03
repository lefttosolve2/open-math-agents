import OMAStatements.S_mse_3889986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3889986.main := by
  intro h
  have h1 := h {0, 1} {0} {1} (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp)
  rcases h1 with h2 | h2
  · have := h2 (show (1 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
    simp at this
  · have := h2 (show (0 : ℕ) ∈ ({0, 1} : Set ℕ) by simp)
    simp at this
