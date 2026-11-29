import OMAStatements.S_mo_335201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 h2 h3 a b
  have h := h3 (d₀ a) b
  rw [h2, h2, h0, h0, h1] at h
  have h' : ba a b + 0 = ba a b + ba a b := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h').symm
