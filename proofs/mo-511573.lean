import OMAStatements.S_mo_511573
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace OMA.S_mo_511573

private abbrev freeObject (A : Type u) [AddCommGroup A] [Module.Free ℤ A] : FreeAb.{u} :=
  ⟨AddCommGrpCat.of A, inferInstanceAs (Module.Free ℤ A)⟩

private abbrev freeHom {A B : FreeAb.{u}} (f : A.obj →+ B.obj) : A ⟶ B :=
  ObjectProperty.homMk (AddCommGrpCat.ofHom f)

private theorem freeHom_ext {A B : FreeAb.{u}} {f g : A ⟶ B}
    (h : ∀ x : A.obj, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (AddCommGrpCat.ext h)

private abbrev tails {J : Type u} [Preorder J] (j : J) := {i : J // j ≤ i}

private def tailEmb {J : Type u} [Preorder J] {i j : J} (h : i ≤ j) :
    tails j ↪ tails i where
  toFun x := ⟨x.val, h.trans x.property⟩
  inj' _ _ e := Subtype.ext (congrArg (fun y : tails i => y.val) e)

private noncomputable def tailDiagram (J : Type u) [Preorder J] : J ⥤ FreeAb.{u}ᵒᵖ where
  obj j := op (freeObject (tails j →₀ ℤ))
  map f := (freeHom (Finsupp.embDomain.addMonoidHom (tailEmb (leOfHom f)))).op
  map_id j := by
    apply Quiver.Hom.unop_inj
    apply freeHom_ext
    intro x
    change Finsupp.embDomain (tailEmb (leOfHom (𝟙 j))) x = x
    have e : tailEmb (leOfHom (𝟙 j)) = Function.Embedding.refl (tails j) := by
      ext t
      rfl
    rw [e, Finsupp.embDomain_refl]
    rfl
  map_comp {i j k} f g := by
    apply Quiver.Hom.unop_inj
    apply freeHom_ext
    intro x
    change Finsupp.embDomain (tailEmb (leOfHom (f ≫ g))) x =
      Finsupp.embDomain (tailEmb (leOfHom f)) (Finsupp.embDomain (tailEmb (leOfHom g)) x)
    have e : tailEmb (leOfHom (f ≫ g)) =
        (tailEmb (leOfHom g)).trans (tailEmb (leOfHom f)) := by
      ext t
      rfl
    rw [e, Finsupp.embDomain_trans_apply]

private abbrev trivialGroup : FreeAb.{u} := freeObject PUnit

private noncomputable def tailCocone (J : Type u) [Preorder J] :
    Cocone (tailDiagram J) where
  pt := op trivialGroup
  ι :=
    { app := fun _ => (freeHom 0).op
      naturality := by
        intro i j f
        apply Quiver.Hom.unop_inj
        apply freeHom_ext
        intro x
        change Finsupp.embDomain (tailEmb (leOfHom f)) (0 : tails j →₀ ℤ) = 0
        exact map_zero (Finsupp.embDomain.addMonoidHom _) }

private theorem tailCocone_eq_zero {J : Type u} [Preorder J] [NoMaxOrder J]
    (s : Cocone (tailDiagram J)) (i : J) (x : s.pt.unop.obj) :
    (s.ι.app i).unop.hom x = 0 := by
  change (s.ι.app i).unop.hom x = (0 : tails i →₀ ℤ)
  apply Finsupp.ext
  intro a
  obtain ⟨j, hj⟩ := exists_gt a.val
  have h := s.w (homOfLE (a.property.trans hj.le))
  have e := congrArg (fun f => f.unop.hom x) h
  change Finsupp.embDomain (tailEmb (a.property.trans hj.le)) ((s.ι.app j).unop.hom x) =
    (s.ι.app i).unop.hom x at e
  rw [← e]
  exact Finsupp.embDomain_of_notMem_range _ _ _ (by
    rintro ⟨b, hb⟩
    exact hj.not_ge ((congrArg (fun y : tails i => y.val) hb) ▸ b.property))

private noncomputable def tailCoconeIsColimit (J : Type u) [Preorder J] [NoMaxOrder J] :
    IsColimit (tailCocone J) where
  desc _ := (freeHom 0).op
  fac s j := by
    apply Quiver.Hom.unop_inj
    apply freeHom_ext
    intro x
    exact (tailCocone_eq_zero s j x).symm
  uniq s m _ := by
    apply Quiver.Hom.unop_inj
    apply freeHom_ext
    intro x
    exact PUnit.ext _ _

private abbrev integers : FreeAb.{u} := freeObject (ULift.{u} ℤ)

private def intToIntegers : ℤ →+ ULift.{u} ℤ where
  toFun n := ⟨n⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem notAccessible : ¬ IsAccessibleCategory.{u} (FreeAb.{u})ᵒᵖ := by
  intro h
  let : IsAccessibleCategory.{u} (FreeAb.{u})ᵒᵖ := h
  have : IsPresentable.{u} (op integers.{u}) := inferInstance
  obtain ⟨κ, hκ, hpres⟩ :=
    Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (op (op integers.{u})))
  let : IsCardinalPresentable (op integers.{u}) κ := hpres
  let := Cardinal.noMaxOrder hκ.out.aleph0_le
  let J := κ.ord.ToType
  let i : J := (IsCardinalFiltered.nonempty J κ).some
  let f : op integers.{u} ⟶ (tailDiagram J).obj i :=
    (freeHom (Finsupp.liftAddHom fun _ => intToIntegers)).op
  let g : op integers.{u} ⟶ (tailDiagram J).obj i := (freeHom 0).op
  have e : f ≫ (tailCocone J).ι.app i = g ≫ (tailCocone J).ι.app i := by
    apply Quiver.Hom.unop_inj
    apply freeHom_ext
    intro x
    change (Finsupp.liftAddHom fun _ : tails i => intToIntegers) 0 = 0
    exact map_zero _
  obtain ⟨j, a, ha⟩ :=
    IsCardinalPresentable.exists_eq_of_isColimit' κ (tailCoconeIsColimit J) f g e
  have he := congrArg (fun m => m.unop.hom (Finsupp.single (⟨j, le_rfl⟩ : tails j) (1 : ℤ))) ha
  change (Finsupp.liftAddHom fun _ => intToIntegers)
    (Finsupp.embDomain (tailEmb (leOfHom a)) (Finsupp.single ⟨j, le_rfl⟩ 1)) = 0 at he
  rw [Finsupp.embDomain_single, Finsupp.liftAddHom_apply_single] at he
  exact one_ne_zero (congrArg ULift.down he)

end OMA.S_mo_511573

open OMA.S_mo_511573 in
theorem OMA.solution : type_of% @OMA.S_mo_511573.main := notAccessible
