import OMAStatements.S_mse_549489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_549489.main := by
  intro h
  obtain ⟨y, hy⟩ := h (Equiv.Perm (Fin 2)) (Equiv.swap 0 1)
  have key : ∀ y : Equiv.Perm (Fin 2), Equiv.swap 0 1 ≠ y ^ 2 := by decide
  exact key y hy
