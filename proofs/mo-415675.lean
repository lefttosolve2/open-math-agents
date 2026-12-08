import OMAStatements.S_mo_415675

open OMA.S_mo_415675

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace OMA.P_mo_415675

universe u₀ u vD uD vE uE

theorem app_eq {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X] (X : C₀ ⥤ D) :
    (comparison Q F).app X = ((Q.lanAdjunction E).homEquiv (X ⋙ F) (Q.lan.obj X ⋙ F)).symm
      (whiskerRight (Q.lanUnit.app X) F ≫ (Functor.associator _ _ _).hom) := by
  apply ((Q.lanAdjunction E).homEquiv _ _).injective
  refine Eq.trans (Adjunction.homEquiv_unit _ _ _ _) (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  have h := unit_mateEquiv_symm (Q.lanAdjunction D) (Q.lanAdjunction E) (rightSquare Q F) X
  rw [lanAdjunction_unit] at h
  exact h.symm

theorem part1 {C₀ : Type u₀} {C : Type u} [SmallCategory C₀] [SmallCategory C]
    {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
    (Q : C₀ ⥤ C) (F : D ⥤ E)
    [∀ X : C₀ ⥤ D, Q.HasLeftKanExtension X]
    [∀ X : C₀ ⥤ E, Q.HasLeftKanExtension X] :
    (IsIso (comparison Q F) ↔ ∀ X : C₀ ⥤ D,
        (Q.leftKanExtension X ⋙ F).IsLeftKanExtension
          (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine forall_congr' (fun X => ?_)
  rw [app_eq]
  exact Q.isIso_lanAdjunction_homEquiv_symm_iff _

end OMA.P_mo_415675

theorem OMA.solution : type_of% @OMA.S_mo_415675.main := by
  intro C₀ C _ _ D _ E _ Q F _ _
  refine ⟨OMA.P_mo_415675.part1 Q F, fun hP hC => ?_⟩
  rw [OMA.P_mo_415675.part1 Q F]
  intro X
  have := hP X
  have : ∀ c, PreservesColimit (CostructuredArrow.proj Q c ⋙ X) F := hC X
  exact PreservesLeftKanExtension.preserves (G := F) (F := X) (L := Q) _ _
