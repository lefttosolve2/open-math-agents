import OMAStatements.S_mse_171108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_171108.main := by
  intro x y h
  rw [Int.even_iff] at h
  rw [Int.odd_iff]
  rcases Int.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Int.even_or_odd' y with ⟨b, rfl | rfl⟩ <;>
    ring_nf at h ⊢ <;> omega
