import OMAStatements.S_mo_254698
import Mathlib

open OMA.S_mo_254698

theorem OMA.solution : type_of% @OMA.S_mo_254698.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z⟩ h
    simp only [V, Set.mem_setOf_eq, g1, g2] at h ⊢
    constructor
    · linarith
    · linear_combination h
  · rintro ⟨x, y, z⟩
    simp [g1]
