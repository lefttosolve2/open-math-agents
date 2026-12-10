import OMAStatements.S_mo_175738
import Mathlib

theorem mo175738_aux : ∀ p : ZMod 4 × ZMod 2, p + p ≠ 0 → p + p = (2, 0) := by decide

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h2 : ((2, 0) : ZMod 4 × ZMod 2) = (1, 0) + (1, 0) := by decide
  have hne : f (2, 0) ≠ 0 := by
    rw [Ne, AddEquiv.map_eq_zero_iff]
    decide
  rw [h2, map_add] at hne ⊢
  exact mo175738_aux _ hne
