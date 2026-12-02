import OMAStatements.S_mo_272626
import Mathlib

open OMA.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨?_, ?_⟩
  · intro V _ H e
    ext v
    exact Iff.rfl
  · refine ⟨{{0, 1, 2}}, {{0, 1}, {1, 2}, {0, 2}}, by decide, ?_⟩
    ext a b
    show (a ≠ b ∧ ∃ e ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e) ↔
      (a ≠ b ∧ ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e)
    revert a b
    decide
