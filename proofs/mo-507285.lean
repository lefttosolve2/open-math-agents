import OMAStatements.S_mo_507285
import Mathlib

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_507285.main := by
  intro C _ _
  refine ⟨preadditiveYoneda, inferInstance, inferInstance, fun X => inferInstance, ?_⟩
  intro X F G _ _ e he h
  obtain ⟨x, hx⟩ := he (op X) ((h.app (op X)).hom (𝟙 X))
  let k : ∀ Y : Cᵒᵖ, (Y.unop ⟶ X) →+ F.obj Y := fun Y =>
    { toFun := fun f => (F.map f.op).hom x
      map_zero' := by rw [Limits.op_zero, F.map_zero]; rfl
      map_add' := fun a b => by rw [op_add, F.map_add]; rfl }
  let g : preadditiveYoneda.obj X ⟶ F :=
    { app := fun Y => AddCommGrpCat.ofHom (k Y)
      naturality := fun Y Y' φ => by
        ext f
        revert f
        rintro (f : Y.unop ⟶ X)
        change (F.map (φ.unop ≫ f).op).hom x = (F.map φ).hom ((F.map f.op).hom x)
        rw [op_comp, Quiver.Hom.op_unop, F.map_comp]; rfl }
  refine ⟨g, ?_⟩
  ext Y f
  revert f
  rintro (f : Y.unop ⟶ X)
  change (e.app Y).hom ((F.map (f : Y.unop ⟶ X).op).hom x) = (h.app Y).hom f
  have h1 := congrArg (fun φ => φ.hom x) (e.naturality (f : Y.unop ⟶ X).op)
  have h2 := congrArg (fun φ => φ.hom (𝟙 X)) (h.naturality (f : Y.unop ⟶ X).op)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h1 h2
  rw [h1]
  change (G.map (f : Y.unop ⟶ X).op).hom ((e.app (op X)).hom x) = _
  rw [hx]
  refine h2.symm.trans ?_
  change (h.app Y).hom (f ≫ 𝟙 X) = _
  rw [Category.comp_id]
