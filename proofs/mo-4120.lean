import OMAStatements.S_mo_4120

open OMA.S_mo_4120
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  have key : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (IsLocalization.lift (M := S) (S := B) hf)
      = CommRingCat.ofHom f := by
    ext x
    exact IsLocalization.lift_eq hf x
  refine ⟨AlgebraicGeometry.Scheme.Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := S) (S := B) hf)).op, ?_⟩
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.op_comp, key]
