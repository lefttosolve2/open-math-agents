import OMAStatements.S_mo_359626
import Mathlib

-- Credit: @mjkang-estrella

namespace OMA.S_mo_359626

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HasLeftDual HasRightDual
open scoped MonoidalCategory

universe v u w z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

local instance tensorLeftIsLeftAdjoint (U : C) : (tensorLeft U).IsLeftAdjoint :=
  (tensorLeftAdjunction (leftDual U) U).isLeftAdjoint

local instance tensorLeftIsRightAdjoint (U : C) : (tensorLeft U).IsRightAdjoint :=
  (tensorLeftAdjunction U (rightDual U)).isRightAdjoint

local instance tensorRightIsLeftAdjoint (U : C) : (tensorRight U).IsLeftAdjoint :=
  (tensorRightAdjunction U (rightDual U)).isLeftAdjoint

local instance tensorRightIsRightAdjoint (U : C) : (tensorRight U).IsRightAdjoint :=
  (tensorRightAdjunction (leftDual U) U).isRightAdjoint

local instance centerForgetFaithful : (Center.forget C).Faithful where
  map_injective := Center.ext _ _

section Lifts

variable {J : Type w} [Category.{z} J] (F : J ⥤ Center C)

/-- For a diagram of central objects, their half-braidings compare the two tensor diagrams. -/
def diagramHalfBraiding (U : C) :
    (F ⋙ Center.forget C) ⋙ tensorRight U ≅ (F ⋙ Center.forget C) ⋙ tensorLeft U :=
  NatIso.ofComponents (fun j => (F.obj j).2.β U) (fun f => (F.map f).comm U)

variable {F} {c : Cone (F ⋙ Center.forget C)} (hc : IsLimit c)

/-- Transport the half-braidings to a limiting vertex using the two tensor limits. -/
noncomputable def limitBraidingIso (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  ((IsLimit.postcomposeHomEquiv (diagramHalfBraiding F U) ((tensorRight U).mapCone c)).symm
    (isLimitOfPreserves (tensorRight U) hc)).conePointUniqueUpToIso
    (isLimitOfPreserves (tensorLeft U) hc)

lemma limitBraidingIso_hom_comp (U : C) (j : J) :
    (limitBraidingIso hc U).hom ≫ (U ◁ c.π.app j) =
      (c.π.app j ▷ U) ≫ ((F.obj j).2.β U).hom := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    ((IsLimit.postcomposeHomEquiv (diagramHalfBraiding F U) ((tensorRight U).mapCone c)).symm
      (isLimitOfPreserves (tensorRight U) hc))
    (isLimitOfPreserves (tensorLeft U) hc) j

noncomputable def limitHalfBraiding : HalfBraiding c.pt where
  β := limitBraidingIso hc
  naturality := by
    intro U V f
    apply (isLimitOfPreserves (tensorLeft V) hc).hom_ext
    intro j
    let p : c.pt ⟶ (F.obj j).1 := c.π.app j
    let b := (F.obj j).2
    have h (T : C) : (limitBraidingIso hc T).hom ≫ (T ◁ p) = (p ▷ T) ≫ (b.β T).hom :=
      limitBraidingIso_hom_comp hc T j
    change ((c.pt ◁ f) ≫ (limitBraidingIso hc V).hom) ≫ (V ◁ p) =
      ((limitBraidingIso hc U).hom ≫ (f ▷ c.pt)) ≫ (V ◁ p)
    simp only [Category.assoc, h V]
    calc
      _ = (p ▷ U) ≫ ((F.obj j).1 ◁ f) ≫ (b.β V).hom := by
        rw [whisker_exchange_assoc p f]
      _ = (p ▷ U) ≫ (b.β U).hom ≫ (f ▷ (F.obj j).1) := by
        rw [b.naturality f]
      _ = _ := by
        rw [← whisker_exchange f p, ← Category.assoc (limitBraidingIso hc U).hom, h U,
          Category.assoc]
  monoidal := by
    intro U V
    apply (isLimitOfPreserves (tensorLeft (U ⊗ V)) hc).hom_ext
    intro j
    let p : c.pt ⟶ (F.obj j).1 := c.π.app j
    let b := (F.obj j).2
    have h (T : C) : (limitBraidingIso hc T).hom ≫ (T ◁ p) = (p ▷ T) ≫ (b.β T).hom :=
      limitBraidingIso_hom_comp hc T j
    change _ ≫ ((U ⊗ V) ◁ p) = _ ≫ ((U ⊗ V) ◁ p)
    calc
      _ = (p ▷ (U ⊗ V)) ≫ (b.β (U ⊗ V)).hom := h (U ⊗ V)
      _ = 𝟙 _ ⊗≫ (((p ▷ U) ≫ (b.β U).hom) ▷ V) ⊗≫ (U ◁ (b.β V).hom) ⊗≫ 𝟙 _ := by
        rw [b.monoidal]
        monoidal
      _ = 𝟙 _ ⊗≫ ((limitBraidingIso hc U).hom ▷ V) ⊗≫
          (U ◁ ((p ▷ V) ≫ (b.β V).hom)) ⊗≫ 𝟙 _ := by
        rw [← h U]
        monoidal
      _ = _ := by
        rw [← h V]
        monoidal

noncomputable def liftLimitCone : Cone F where
  pt := ⟨c.pt, limitHalfBraiding hc⟩
  π :=
    { app := fun j => ⟨c.π.app j, fun U => (limitBraidingIso_hom_comp hc U j).symm⟩
      naturality := fun j k f => by
        erw [Functor.const_obj_map, Category.id_comp]
        exact Center.ext _ _ (c.w f).symm }

noncomputable def liftLimitIsLimit : IsLimit (liftLimitCone hc) := by
  refine IsLimit.ofFaithful (Center.forget C) (show IsLimit _ from hc) ?_ ?_
  · intro s
    refine ⟨hc.lift ((Center.forget C).mapCone s), fun U => ?_⟩
    apply (isLimitOfPreserves (tensorLeft U) hc).hom_ext
    intro j
    let l := hc.lift ((Center.forget C).mapCone s)
    have fac : l ≫ c.π.app j = (s.π.app j).f := hc.fac _ j
    change ((l ▷ U) ≫ (limitBraidingIso hc U).hom) ≫ (U ◁ c.π.app j) =
      ((s.pt.2.β U).hom ≫ (U ◁ l)) ≫ (U ◁ c.π.app j)
    simp only [Category.assoc]
    erw [limitBraidingIso_hom_comp, ← Category.assoc (l ▷ U), ← comp_whiskerRight,
      ← whiskerLeft_comp, fac]
    exact (s.π.app j).comm U
  · intro s
    rfl

noncomputable local instance centerCreatesLimit : CreatesLimit F (Center.forget C) :=
  createsLimitOfReflectsIso fun _ hc =>
    { liftedCone := liftLimitCone hc
      validLift := Cone.ext (Iso.refl _) (fun _ => (Category.id_comp _).symm)
      makesLimit := liftLimitIsLimit hc }

end Lifts

section ColimitLifts

variable {J : Type w} [Category.{z} J] {F : J ⥤ Center C}
  {c : Cocone (F ⋙ Center.forget C)} (hc : IsColimit c)

/-- Transport the half-braidings to a colimiting vertex using the two tensor colimits. -/
noncomputable def colimitBraidingIso (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  (isColimitOfPreserves (tensorRight U) hc).coconePointUniqueUpToIso
    ((IsColimit.precomposeHomEquiv (diagramHalfBraiding F U) ((tensorLeft U).mapCocone c)).symm
      (isColimitOfPreserves (tensorLeft U) hc))

lemma colimitBraidingIso_comp_hom (U : C) (j : J) :
    (c.ι.app j ▷ U) ≫ (colimitBraidingIso hc U).hom =
      ((F.obj j).2.β U).hom ≫ (U ◁ c.ι.app j) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitOfPreserves (tensorRight U) hc)
    ((IsColimit.precomposeHomEquiv (diagramHalfBraiding F U) ((tensorLeft U).mapCocone c)).symm
      (isColimitOfPreserves (tensorLeft U) hc)) j

noncomputable def colimitHalfBraiding : HalfBraiding c.pt where
  β := colimitBraidingIso hc
  naturality := by
    intro U V f
    apply (isColimitOfPreserves (tensorRight U) hc).hom_ext
    intro j
    let p : (F.obj j).1 ⟶ c.pt := c.ι.app j
    let b := (F.obj j).2
    have h (T : C) : (p ▷ T) ≫ (colimitBraidingIso hc T).hom = (b.β T).hom ≫ (T ◁ p) :=
      colimitBraidingIso_comp_hom hc T j
    change (p ▷ U) ≫ (c.pt ◁ f) ≫ (colimitBraidingIso hc V).hom =
      (p ▷ U) ≫ (colimitBraidingIso hc U).hom ≫ (f ▷ c.pt)
    rw [← whisker_exchange_assoc p f, h V]
    calc
      _ = (b.β U).hom ≫ (f ▷ (F.obj j).1) ≫ (V ◁ p) := by
        rw [← Category.assoc, b.naturality f, Category.assoc]
      _ = _ := by
        erw [← whisker_exchange f p, ← Category.assoc, ← Category.assoc (p ▷ U), h U]
  monoidal := by
    intro U V
    apply (isColimitOfPreserves (tensorRight (U ⊗ V)) hc).hom_ext
    intro j
    let p : (F.obj j).1 ⟶ c.pt := c.ι.app j
    let b := (F.obj j).2
    have h (T : C) : (p ▷ T) ≫ (colimitBraidingIso hc T).hom = (b.β T).hom ≫ (T ◁ p) :=
      colimitBraidingIso_comp_hom hc T j
    change (p ▷ (U ⊗ V)) ≫ _ = (p ▷ (U ⊗ V)) ≫ _
    calc
      _ = (b.β (U ⊗ V)).hom ≫ ((U ⊗ V) ◁ p) := h (U ⊗ V)
      _ = 𝟙 _ ⊗≫ ((b.β U).hom ▷ V) ⊗≫ (U ◁ ((b.β V).hom ≫ (V ◁ p))) ⊗≫ 𝟙 _ := by
        rw [b.monoidal]
        monoidal
      _ = 𝟙 _ ⊗≫ (((b.β U).hom ≫ (U ◁ p)) ▷ V) ⊗≫
          (U ◁ (colimitBraidingIso hc V).hom) ⊗≫ 𝟙 _ := by
        rw [← h V]
        monoidal
      _ = _ := by
        rw [← h U]
        monoidal

noncomputable def liftColimitCocone : Cocone F where
  pt := ⟨c.pt, colimitHalfBraiding hc⟩
  ι :=
    { app := fun j => ⟨c.ι.app j, fun U => colimitBraidingIso_comp_hom hc U j⟩
      naturality := fun j k f => by
        erw [Functor.const_obj_map, Category.comp_id]
        exact Center.ext _ _ (c.w f) }

noncomputable def liftColimitIsColimit : IsColimit (liftColimitCocone hc) := by
  refine IsColimit.ofFaithful (Center.forget C) (show IsColimit _ from hc) ?_ ?_
  · intro s
    refine ⟨hc.desc ((Center.forget C).mapCocone s), fun U => ?_⟩
    apply (isColimitOfPreserves (tensorRight U) hc).hom_ext
    intro j
    let d := hc.desc ((Center.forget C).mapCocone s)
    have fac : c.ι.app j ≫ d = (s.ι.app j).f := hc.fac _ j
    change (c.ι.app j ▷ U) ≫ (d ▷ U) ≫ (s.pt.2.β U).hom =
      (c.ι.app j ▷ U) ≫ (colimitBraidingIso hc U).hom ≫ (U ◁ d)
    erw [← Category.assoc (c.ι.app j ▷ U) (d ▷ U), ← comp_whiskerRight,
      ← Category.assoc (c.ι.app j ▷ U) (colimitBraidingIso hc U).hom,
      colimitBraidingIso_comp_hom, Category.assoc, ← whiskerLeft_comp, fac]
    exact (s.ι.app j).comm U
  · intro s
    rfl

noncomputable local instance centerCreatesColimit : CreatesColimit F (Center.forget C) :=
  createsColimitOfReflectsIso fun _ hc =>
    { liftedCocone := liftColimitCocone hc
      validLift := Cocone.ext (Iso.refl _) (fun _ => Category.comp_id _)
      makesColimit := liftColimitIsColimit hc }

end ColimitLifts

section Additivity

variable [Abelian C]

local instance tensorLeftAdditive (U : C) : (tensorLeft U).Additive :=
  Functor.additive_of_preserves_binary_products (tensorLeft U)

local instance tensorRightAdditive (U : C) : (tensorRight U).Additive :=
  Functor.additive_of_preserves_binary_products (tensorRight U)

/-- The morphisms compatible with the half-braidings form an additive subgroup. -/
def centralHomSubgroup (X Y : Center C) : AddSubgroup (X.1 ⟶ Y.1) where
  carrier := {f | ∀ U : C, (f ▷ U) ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ (U ◁ f)}
  zero_mem' := by
    intro U
    change (tensorRight U).map 0 ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ (tensorLeft U).map 0
    simp only [Functor.map_zero, zero_comp, comp_zero]
  add_mem' {f g} hf hg := by
    intro U
    change (tensorRight U).map (f + g) ≫ (Y.2.β U).hom =
      (X.2.β U).hom ≫ (tensorLeft U).map (f + g)
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) (hf U) (hg U)
  neg_mem' {f} hf := by
    intro U
    change (tensorRight U).map (-f) ≫ (Y.2.β U).hom =
      (X.2.β U).hom ≫ (tensorLeft U).map (-f)
    simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg (hf U)

def centralHomEquiv (X Y : Center C) : (X ⟶ Y) ≃ centralHomSubgroup X Y where
  toFun f := ⟨f.f, f.comm⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

local instance centerPreadditive : Preadditive (Center C) where
  homGroup X Y := (centralHomEquiv X Y).addCommGroup
  add_comp X Y Z f g h := Center.ext _ _ <| by
    change (f.f + g.f) ≫ h.f = f.f ≫ h.f + g.f ≫ h.f
    exact Preadditive.add_comp _ _ _ _ _ _
  comp_add X Y Z f g h := Center.ext _ _ <| by
    change f.f ≫ (g.f + h.f) = f.f ≫ g.f + f.f ≫ h.f
    exact Preadditive.comp_add _ _ _ _ _ _

local instance centerForgetAdditive : (Center.forget C).Additive where
  map_add := rfl

/-- The forgetful functor preserves kernels and cokernels, so the abelian coimage
comparison is invertible by reflection of isomorphisms. -/
theorem centerAbelian : Nonempty (Abelian (Center C)) := by
  let _ : CreatesFiniteLimits (Center.forget C) := ⟨fun _ _ _ => ⟨centerCreatesLimit⟩⟩
  let _ : CreatesFiniteColimits (Center.forget C) := ⟨fun _ _ _ => ⟨centerCreatesColimit⟩⟩
  have : HasFiniteLimits (Center C) :=
    hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (Center.forget C)
  have : HasFiniteColimits (Center C) :=
    hasFiniteColimits_of_hasColimits_of_createsFiniteColimits (Center.forget C)
  have : ∀ {X Y : Center C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    have : IsIso ((Center.forget C).map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso
        (Abelian.PreservesCoimageImageComparison.iso (Center.forget C) f).hom).mpr inferInstance
    exact isIso_of_reflects_iso _ (Center.forget C)
  exact ⟨Abelian.ofCoimageImageComparisonIsIso⟩

end Additivity

end OMA.S_mo_359626

theorem OMA.solution : type_of% @OMA.S_mo_359626.main := by
  intro C _ _ _ _
  exact OMA.S_mo_359626.centerAbelian (C := C)
