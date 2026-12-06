import OMAStatements.S_mo_405775
import Mathlib

/-!
# Proof of mo-405775

Given an enriched presheaf `P : Cᵒᵖ ⥤ V` represented by `L : C` via an isomorphism
`i : (eHomFunctor V C).flip.obj L ≅ P`, the ordinary presheaf
`F := P ⋙ coyoneda.obj (op (𝟙_ V))` sends `op X` to `𝟙_ V ⟶ P.obj (op X)`.
For any `(op T, η)` in `F.Elements`, naturality of `i` together with `eHomEquiv V`
shows that morphisms `T ⟶ L` correspond bijectively via `g ↦ F.map g.op u` to elements
`η : 𝟙_ V ⟶ P.obj (op T)`, where `u = eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)`.
Hence `(op L, u)` is initial in `F.Elements`, so its opposite is terminal in `(F.Elements)ᵒᵖ`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

namespace OMA_mo_405775

private lemma eHomEquiv_id_comp_map {V : Type*} [Category V] [MonoidalCategory V]
    {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]
    {T L : C} (g : T ⟶ L) :
    eHomEquiv V (𝟙 L) ≫ ((eHomFunctor V C).flip.obj L).map g.op = eHomEquiv V g := by
  have h1 := eHomEquiv_comp V g (𝟙 L)
  rw [Category.comp_id] at h1
  rw [h1, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  have hr : ((eHomFunctor V C).flip.obj L).map g.op =
      (λ_ (L ⟶[V] L)).inv ≫ (eHomEquiv V g ▷ (L ⟶[V] L)) ≫ eComp V T L L := by
    simp only [Functor.flip_obj_map, eHomFunctor]
    rfl
  erw [hr]
  rfl

end OMA_mo_405775

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i
  dsimp only
  let F := P ⋙ coyoneda.obj (op (𝟙_ V))
  let u : F.obj (op L) := eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)
  let tgt : F.Elements := F.elementsMk (op L) u
  have hmap_eq : ∀ (X : Cᵒᵖ) (f : op L ⟶ X),
      ConcreteCategory.hom (F.map f) u = eHomEquiv V f.unop ≫ i.hom.app X := by
    intro X f
    change (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map f = _
    erw [Category.assoc, ← i.hom.naturality f]
    simp only [Functor.flip_obj_map]
    erw [← Category.assoc]
    congr 1
    exact OMA_mo_405775.eHomEquiv_id_comp_map f.unop
  refine ⟨IsTerminal.ofUniqueHom ?_ ?_⟩
  · intro X
    let g : X.unop.fst.unop ⟶ L := (eHomEquiv V).symm (X.unop.snd ≫ i.inv.app X.unop.fst)
    have hprop : ConcreteCategory.hom (F.map g.op) u = X.unop.snd := by
      rw [hmap_eq X.unop.fst g.op]
      change eHomEquiv V g ≫ i.hom.app X.unop.fst = X.unop.snd
      dsimp [g]
      rw [Equiv.apply_symm_apply]
      erw [Category.assoc, i.inv_hom_id_app, Category.comp_id]
    exact Quiver.Hom.op ⟨g.op, hprop⟩
  · intro X m
    apply Quiver.Hom.unop_inj
    have hprop : ConcreteCategory.hom (F.map m.unop.val) u = X.unop.snd := m.unop.property
    rw [hmap_eq X.unop.fst m.unop.val] at hprop
    have hm : m.unop.val.unop =
        (eHomEquiv V).symm (X.unop.snd ≫ i.inv.app X.unop.fst) := by
      apply (eHomEquiv V).injective
      rw [Equiv.apply_symm_apply]
      have hcomp := congrArg (fun z => z ≫ i.inv.app X.unop.fst) hprop
      erw [Category.assoc, i.hom_inv_id_app, Category.comp_id] at hcomp
      exact hcomp
    ext
    exact Quiver.Hom.unop_inj hm
