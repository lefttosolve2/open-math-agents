import OMAStatements.S_mo_332236

/-!
Integer constants in the additive group of global sections form a subgroup
functor. The two distinct constants on the two copies of the base cannot be
the restrictions of one constant on their coproduct. The coproduct universal
property would supply such a section if the subgroup functor were representable.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace OMAConstantSections

universe u

private abbrev sectionRings (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Over.forget S).op ⋙ Scheme.Γ

private def underlyingAddGroup : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom f.hom.toAddMonoidHom.toMultiplicative
  map_id A := by apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl

private def integers (A : CommRingCat.{u}) : AddSubgroup A :=
  AddSubgroup.zmultiples (1 : A)

private theorem mem_integers {A : CommRingCat.{u}} {x : A} :
    x ∈ integers A ↔ ∃ n : ℤ, (n : A) = x := by
  simp [integers, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

private def integerHom {A B : CommRingCat.{u}} (f : A ⟶ B) : integers A →+ integers B :=
  (f.hom.toAddMonoidHom.comp (integers A).subtype).codRestrict (integers B) (by
    intro x
    obtain ⟨n, hn⟩ := mem_integers.mp x.property
    exact mem_integers.mpr ⟨n, by change (n : B) = f x.val; rw [← hn, map_intCast]⟩)

private def constantGroup : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative (integers A))
  map f := GrpCat.ofHom (integerHom f).toMultiplicative
  map_id A := by apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl

private def includeConstants : constantGroup.{u} ⟶ underlyingAddGroup.{u} where
  app A := GrpCat.ofHom (integers A).subtype.toMultiplicative
  naturality := by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem mono_includeConstants (A : CommRingCat.{u}) : Mono (includeConstants.app A) := by
  apply ConcreteCategory.mono_of_injective
  exact Subtype.val_injective

private noncomputable abbrev affineLine (S : Scheme.{u}) : Over S :=
  Over.mk (𝔸(PUnit.{u+1}; S) ↘ S)

private noncomputable def sectionsEquiv {S : Scheme.{u}} (T : Over S) :
    (T ⟶ affineLine S) ≃ Multiplicative Γ(T.left, ⊤) where
  toFun f := Multiplicative.ofAdd (f.left.appTop (AffineSpace.coord S PUnit.unit))
  invFun x := Over.homMk
    (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u+1} => Multiplicative.toAdd x)) (by simp)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · simpa using f.w.symm
    · intro i
      cases i
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv x := AffineSpace.homOfVector_appTop_coord _ _ _

private noncomputable def representSections (S : Scheme.{u}) :
    yoneda.obj (affineLine S) ≅ ((sectionRings S ⋙ underlyingAddGroup) ⋙ forget GrpCat.{u}) := by
  refine NatIso.ofComponents (fun T => (sectionsEquiv T.unop).toIso) ?_
  intro T U f
  apply ConcreteCategory.hom_ext
  intro g
  change Multiplicative.ofAdd ((f.unop.left ≫ g.left).appTop _) =
    Multiplicative.ofAdd (f.unop.left.appTop (g.left.appTop _))
  rfl

private abbrev consts (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  sectionRings S ⋙ constantGroup

private def constSection (A : CommRingCat.{u}) (n : ℤ) : constantGroup.obj A :=
  Multiplicative.ofAdd (⟨(n : A), mem_integers.mpr ⟨n, rfl⟩⟩ : integers A)

private def constValue {A : CommRingCat.{u}} (x : constantGroup.obj A) : A :=
  (Multiplicative.toAdd x).val

private theorem constValue_map {A B : CommRingCat.{u}} (f : A ⟶ B)
    (x : constantGroup.obj A) (n : ℤ) (hx : constValue x = (n : A)) :
    constValue (constantGroup.map f x) = (n : B) := by
  change f (constValue x) = (n : B)
  rw [hx, map_intCast]

private theorem constants_not_representable {S : Scheme.{u}} (hn : (0 : Γ(S, ⊤)) ≠ 1)
    (R : Over S) (e : yoneda.obj R ≅ (consts S ⋙ forget GrpCat.{u})) : False := by
  let T : Over S := Over.mk (𝟙 S)
  let U : Over S := T ⨿ T
  let A : CommRingCat.{u} := (sectionRings S).obj (op T)
  let B : CommRingCat.{u} := (sectionRings S).obj (op U)
  let x₀ := constSection A 0
  let x₁ := constSection A 1
  let g₀ : T ⟶ R := e.inv.app (op T) x₀
  let g₁ : T ⟶ R := e.inv.app (op T) x₁
  let g : U ⟶ R := coprod.desc g₀ g₁
  let x : constantGroup.obj B := e.hom.app (op U) g
  let l : T ⟶ U := coprod.inl
  let r : T ⟶ U := coprod.inr
  have hl : constantGroup.map ((sectionRings S).map l.op) x = x₀ := by
    have hh := CategoryTheory.congr_fun (e.hom.naturality l.op) g
    change e.hom.app (op T) (l ≫ g) = constantGroup.map ((sectionRings S).map l.op) x at hh
    rw [show l ≫ g = g₀ from coprod.inl_desc g₀ g₁] at hh
    exact hh.symm.trans (CategoryTheory.congr_fun (e.app (op T)).inv_hom_id x₀)
  have hr : constantGroup.map ((sectionRings S).map r.op) x = x₁ := by
    have hh := CategoryTheory.congr_fun (e.hom.naturality r.op) g
    change e.hom.app (op T) (r ≫ g) = constantGroup.map ((sectionRings S).map r.op) x at hh
    rw [show r ≫ g = g₁ from coprod.inr_desc g₀ g₁] at hh
    exact hh.symm.trans (CategoryTheory.congr_fun (e.app (op T)).inv_hom_id x₁)
  obtain ⟨n, hn'⟩ := mem_integers.mp (Multiplicative.toAdd x).property
  have hval : constValue x = (n : B) := hn'.symm
  have h₀ := constValue_map ((sectionRings S).map l.op) x n hval
  have h₁ := constValue_map ((sectionRings S).map r.op) x n hval
  rw [hl] at h₀
  rw [hr] at h₁
  apply hn
  have h := h₀.trans h₁.symm
  change ((0 : ℤ) : Γ(S, ⊤)) = ((1 : ℤ) : Γ(S, ⊤)) at h
  simpa only [Int.cast_zero, Int.cast_one] using h

theorem contra : type_of% @OMA.S_mo_332236.main.{u} := by
  intro h
  let Z := CommRingCat.of (ULift.{u} ℤ)
  let S : Scheme.{u} := Spec Z
  have hn : (0 : Γ(S, ⊤)) ≠ 1 := by
    intro e
    have he := congrArg (Scheme.ΓSpecIso Z).hom e
    have he' : (0 : ULift.{u} ℤ) = 1 := by simpa only [map_zero, map_one] using he
    exact zero_ne_one he'
  let j : consts S ⟶ sectionRings S ⋙ underlyingAddGroup :=
    Functor.whiskerLeft (sectionRings S) includeConstants
  obtain ⟨R, ⟨e⟩⟩ := h S (affineLine S) (sectionRings S ⋙ underlyingAddGroup) (consts S)
    ⟨representSections S⟩ j (fun T => mono_includeConstants ((sectionRings S).obj T))
  exact constants_not_representable hn R e

end OMAConstantSections

theorem OMA.solution : type_of% @OMA.S_mo_332236.main :=
  OMAConstantSections.contra
