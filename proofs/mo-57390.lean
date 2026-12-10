import OMAStatements.S_mo_57390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57390.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _ hΩ m hm
  have : Algebra.FormallyUnramified A B := ⟨hΩ⟩
  have : Algebra.EssFiniteType A B := inferInstance
  rw [← Ideal.isRadical_iff_quotient_reduced]
  have := hm
  exact Algebra.FormallyUnramified.isRadical_map_isMaximal (A := A) (B := B) (p := m)
