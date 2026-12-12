import OMAStatements.S_mo_323466
import Mathlib

/-!
The statement is false as formalised: take X = Spec ℚ with the identity morphism
(smooth, integral, projective by the IsIso case), U = univ and z = 0. X has one
point, so it has no strict chain D ⊂ C of nonempty sets, hence no Curve.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323466.main) := by
  intro h
  obtain ⟨C, hC, _, _⟩ := h ℚ (Spec (CommRingCat.of ℚ)) (𝟙 _) inferInstance inferInstance
    (Or.inl inferInstance) Set.univ isOpen_univ dense_univ 0
  obtain ⟨_, _, ⟨D, _, hDirr, hDC⟩, _⟩ := hC
  apply hDC.2
  intro p _
  obtain ⟨d, hd⟩ := hDirr.nonempty
  rwa [Subsingleton.elim p d]
