import OMAStatements.S_mo_351734
import Mathlib

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  refine ⟨minpoly.natDegree_le α, Module.finrank F⟮α⟯ E, ?_⟩
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
  exact (Module.finrank_mul_finrank F F⟮α⟯ E).symm