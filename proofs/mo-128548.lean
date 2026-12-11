import OMAStatements.S_mo_128548

namespace OMA.P_mo_128548

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.MonoidalCategory

/-! ### Part 1 & Part 2: 0-to-1 and 1-to-2 Delooping / Looping Equivalences -/

private theorem part1 (M : Type) [Monoid M] :
    Nonempty (M ≃* End (SingleObj.star M)) :=
  ⟨SingleObj.toEnd M⟩

private theorem part2 (C : Type) [Category.{0} C] [MonoidalCategory C] :
    Nonempty (EndMonoidal (MonoidalSingleObj.star C) ≌ C) ∧
      (MonoidalSingleObj.endMonoidalStarFunctor C).IsEquivalence :=
  ⟨⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence C⟩, inferInstance⟩

/-! ### Part 3: Translation Category `TG := Under (SingleObj.star G)` -/

private def underEquiv (G : Type) [Group G] : Under (SingleObj.star G) ≃ G where
  toFun x := x.hom
  invFun g := Under.mk (g : SingleObj.star G ⟶ SingleObj.star G)
  left_inv x := by
    rcases x with ⟨⟨⟩, r, h⟩
    cases r
    rfl
  right_inv _ := rfl

private def underHomDefault {G : Type} [Group G]
    (x y : Under (SingleObj.star G)) : x ⟶ y :=
  let gx : G := x.hom
  let gy : G := y.hom
  Under.homMk (gy * gx⁻¹ : SingleObj.star G ⟶ SingleObj.star G) (by
    have hw : (gy * gx⁻¹) * gx = gy := inv_mul_cancel_right gy gx
    exact hw)

private lemma underHom_uniq {G : Type} [Group G]
    {x y : Under (SingleObj.star G)} (u : x ⟶ y) : u = underHomDefault x y := by
  ext
  have hw : (u.right : G) * (x.hom : G) = (y.hom : G) := u.w
  exact eq_mul_inv_of_mul_eq hw

private lemma underHom_eq {G : Type} [Group G]
    {x y : Under (SingleObj.star G)} (u v : x ⟶ y) : u = v :=
  (underHom_uniq u).trans (underHom_uniq v).symm

private def underIso {G : Type} [Group G] (x y : Under (SingleObj.star G)) : x ≅ y where
  hom := underHomDefault x y
  inv := underHomDefault y x
  hom_inv_id := underHom_eq _ _
  inv_hom_id := underHom_eq _ _

private def underEquivPUnit (G : Type) [Group G] :
    Under (SingleObj.star G) ≌ Discrete PUnit where
  functor :=
    { obj := fun _ => ⟨PUnit.unit⟩
      map := fun _ => 𝟙 _ }
  inverse :=
    { obj := fun _ => Under.mk (𝟙 (SingleObj.star G))
      map := fun _ => 𝟙 _ }
  unitIso := NatIso.ofComponents
    (fun x => underIso x (Under.mk (𝟙 (SingleObj.star G))))
    (fun _ => underHom_eq _ _)
  counitIso := NatIso.ofComponents
    (fun ⟨⟨⟩⟩ => Iso.refl _)
    (fun {x y} _ => by
      rcases x with ⟨⟨⟩⟩
      rcases y with ⟨⟨⟩⟩
      exact Subsingleton.elim _ _)

private theorem not_equiv_discrete (G : Type) [Group G] (hnt : Nontrivial G) :
    ¬ Nonempty (Discrete (End (SingleObj.star G)) ≌ Under (SingleObj.star G)) := by
  rintro ⟨e⟩
  rcases exists_pair_ne G with ⟨g₁, g₂, hne⟩
  let a₁ : Discrete (End (SingleObj.star G)) := ⟨SingleObj.toEnd G g₁⟩
  let a₂ : Discrete (End (SingleObj.star G)) := ⟨SingleObj.toEnd G g₂⟩
  have u : e.functor.obj a₁ ⟶ e.functor.obj a₂ := underHomDefault _ _
  have v : a₁ ⟶ a₂ := e.unitIso.hom.app a₁ ≫ e.inverse.map u ≫ e.unitIso.inv.app a₂
  have heq : SingleObj.toEnd G g₁ = SingleObj.toEnd G g₂ := Discrete.eq_of_hom v
  exact hne ((SingleObj.toEnd G).injective heq)

private theorem part3 (G : Type) [Group G] :
    Nonempty (Under (SingleObj.star G) ≃ G) ∧
      (∀ x y : Under (SingleObj.star G), Nonempty (Unique (x ⟶ y))) ∧
      Nonempty (Under (SingleObj.star G) ≌ Discrete PUnit) ∧
      (Nontrivial G →
        ¬ Nonempty (Discrete (End (SingleObj.star G)) ≌ Under (SingleObj.star G))) :=
  ⟨⟨underEquiv G⟩,
   fun x y => ⟨⟨⟨underHomDefault x y⟩, underHom_uniq⟩⟩,
   ⟨underEquivPUnit G⟩,
   not_equiv_discrete G⟩

/-! ### Part 4: Monoidal Structure on `TG` and Delooping `MonoidalSingleObj TG` -/

private theorem part4 (G : Type) [Group G] :
    ∃ _inst : MonoidalCategory (Under (SingleObj.star G)),
      (∀ x y : Under (SingleObj.star G), (x ⊗ y).hom = y.hom ≫ x.hom) ∧
      (𝟙_ (Under (SingleObj.star G))).hom = 𝟙 (SingleObj.star G) ∧
      Nonempty ((MonoidalSingleObj.star (Under (SingleObj.star G)) ⟶
        MonoidalSingleObj.star (Under (SingleObj.star G))) ≃ G) ∧
      (∀ f g : MonoidalSingleObj.star (Under (SingleObj.star G)) ⟶
          MonoidalSingleObj.star (Under (SingleObj.star G)),
        Nonempty (Unique (f ⟶ g))) ∧
      Nonempty (EndMonoidal (MonoidalSingleObj.star (Under (SingleObj.star G))) ≌
        Under (SingleObj.star G)) := by
  let inst : MonoidalCategory (Under (SingleObj.star G)) :=
    { tensorObj := fun x y => Under.mk (y.hom ≫ x.hom)
      whiskerLeft := fun _ _ _ _ => underHomDefault _ _
      whiskerRight := fun _ _ => underHomDefault _ _
      tensorUnit := Under.mk (𝟙 (SingleObj.star G))
      associator := fun _ _ _ => underIso _ _
      leftUnitor := fun _ => underIso _ _
      rightUnitor := fun _ => underIso _ _
      tensorHom_def := fun _ _ => underHom_eq _ _
      id_tensorHom_id := fun _ _ => underHom_eq _ _
      tensorHom_comp_tensorHom := fun _ _ _ _ => underHom_eq _ _
      whiskerLeft_id := fun _ _ => underHom_eq _ _
      id_whiskerRight := fun _ _ => underHom_eq _ _
      associator_naturality := fun _ _ _ => underHom_eq _ _
      leftUnitor_naturality := fun _ => underHom_eq _ _
      rightUnitor_naturality := fun _ => underHom_eq _ _
      pentagon := fun _ _ _ _ => underHom_eq _ _
      triangle := fun _ _ => underHom_eq _ _ }
  refine ⟨inst, fun _ _ => rfl, rfl, ⟨underEquiv G⟩,
    fun f g => ⟨⟨⟨underHomDefault f g⟩, underHom_uniq⟩⟩,
    ⟨MonoidalSingleObj.endMonoidalStarFunctorEquivalence (Under (SingleObj.star G))⟩⟩

/-! ### Part 5: Universal `G`-Torsor / Discrete Opfibration `Under.forget` -/

private theorem part5 (G : Type) [Group G] (x : Under (SingleObj.star G))
    (g : SingleObj.star G ⟶ SingleObj.star G) :
    ∃! y : Under (SingleObj.star G),
      ∃ u : x ⟶ y, (Under.forget (SingleObj.star G)).map u = g := by
  refine ⟨Under.mk (x.hom ≫ g), ⟨Under.homMk g rfl, rfl⟩, ?_⟩
  rintro y ⟨u, hu⟩
  have hhom : y.hom = x.hom ≫ g := by
    have hw : x.hom ≫ u.right = y.hom := u.w
    rw [← hw]
    exact congrArg (x.hom ≫ ·) hu
  rcases y with ⟨⟨⟩, r, h⟩
  cases r
  change h = x.hom ≫ g at hhom
  subst hhom
  rfl

end OMA.P_mo_128548

theorem OMA.solution : type_of% @OMA.S_mo_128548.main :=
  ⟨OMA.P_mo_128548.part1,
   OMA.P_mo_128548.part2,
   OMA.P_mo_128548.part3,
   OMA.P_mo_128548.part4,
   OMA.P_mo_128548.part5⟩
