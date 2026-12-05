import OMAStatements.S_mo_135135
import Mathlib
open CategoryTheory Opposite OMA.S_mo_135135
noncomputable section
private def collapse (s : Shape) : s ⟶ inclusion.obj (SimplexCategory.mk 0) := fun _ => 0
private def down (s : SimplexCategory) : s ⟶ SimplexCategory.mk 0 := SimplexCategory.Hom.mk (OrderHom.const _ 0)
private def extend {A : Type} (F : Shapeᵒᵖ ⥤ Type) (k : A ⟶ F.obj (op (inclusion.obj (SimplexCategory.mk 0)))) : (Functor.const _).obj A ⟶ F where
  app s := k ≫ F.map (collapse s.unop).op
  naturality a b f := by
    change 𝟙 A ≫ _ = (_ ≫ _) ≫ _
    rw [Category.id_comp, Category.assoc, ← F.map_comp]
    rfl
theorem OMA.solution : type_of% @OMA.S_mo_135135.main := by
  intro A
  let X : SSet := (Functor.const _).obj A
  let Y : Shapeᵒᵖ ⥤ Type := (Functor.const _).obj A
  let e : X ⟶ L.obj (H.obj X) := adj.unit.app X
  let r : H.obj X ⟶ Y := (adj.homEquiv X Y).symm (𝟙 X)
  have hr : e ≫ L.map r = 𝟙 X := (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  let j := extend (H.obj X) (A := A) (e.app (op (SimplexCategory.mk 0)))
  have hj : L.map j = e := by
    apply NatTrans.ext
    funext s
    have n := (e.naturality (down s.unop).op).symm
    change _ = 𝟙 A ≫ e.app s at n
    exact n.trans (Category.id_comp _)
  have h : r ≫ j = 𝟙 _ := by
    apply (adj.homEquiv X _).injective
    change e ≫ L.map (r ≫ j) = e ≫ L.map (𝟙 _)
    rw [L.map_comp, ← Category.assoc, hr, L.map_id, Category.comp_id]
    exact (Category.id_comp (L.map j)).trans hj
  change IsIso e
  exact ⟨⟨L.map r, hr, by rw [← hj, ← L.map_comp, h, L.map_id]⟩⟩
end
