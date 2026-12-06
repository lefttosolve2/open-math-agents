import OMAStatements.S_mo_504339
import Mathlib

/-!
# Proof for mo-504339: Presheaf Yoneda natural isomorphism

Builds the natural isomorphism
`(whiskeringRight Cᵒᵖ (Type v) (Type (max u v))).obj uliftFunctor.{u} ≅ yoneda ⋙ (whiskeringLeft ...).obj yoneda.op`
componentwise from `Equiv.ulift.trans yonedaEquiv.symm`, discharging naturality in
the object and presheaf arguments via `yonedaEquiv_symm_naturality_left` and
`yonedaEquiv_symm_naturality_right`.
-/

namespace OMA.P_mo_504339

open CategoryTheory CategoryTheory.Functor

universe u v

private def componentIso {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type v) :
    ((whiskeringRight Cᵒᵖ (Type v) (Type (max u v))).obj uliftFunctor.{u}).obj F ≅
      (yoneda (C := Cᵒᵖ ⥤ Type v) ⋙
        (whiskeringLeft Cᵒᵖ (Cᵒᵖ ⥤ Type v)ᵒᵖ (Type (max u v))).obj
          (yoneda (C := C)).op).obj F := by
  refine NatIso.ofComponents
    (fun c => Equiv.toIso (Equiv.ulift.trans (yonedaEquiv (C := C) (X := c.unop) (F := F)).symm)) ?_
  intro c c' g
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact (yonedaEquiv_symm_naturality_left g.unop F x.down).symm

end OMA.P_mo_504339

/-- Proof of `OMA.S_mo_504339.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨CategoryTheory.NatIso.ofComponents (fun F => OMA.P_mo_504339.componentIso F) ?_⟩
  intro F F' τ
  refine CategoryTheory.NatTrans.ext (funext fun c =>
    CategoryTheory.ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact (CategoryTheory.yonedaEquiv_symm_naturality_right c.unop τ x.down).symm
