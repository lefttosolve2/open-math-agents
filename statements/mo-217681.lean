import Mathlib

/-!
# MO 217681: Dominant pivotal tensor functors and the categorical regular object

Source: https://mathoverflow.net/questions/217681

Let `C` and `D` be spherical fusion categories over `ℂ`, and let `F : C ⥤ D` be a dominant
pivotal tensor functor. Define the categorical regular element
`Ω_C = ∑ X ∈ Irr(C), dim_C(X) • [X]` and global categorical dimension
`dim(C) = ∑ X ∈ Irr(C), dim_C(X)^2`.

Question: Are there any dominant pivotal functors such that `Ω_C` is not mapped onto a
multiple of `Ω_D`? For which pivotal, dominant tensor functors does
`F(Ω_C) = (dim(C) / dim(D)) • Ω_D` hold?

Answer: Every dominant pivotal tensor functor between spherical fusion categories over `ℂ`
satisfies `dim(D) ≠ 0` and `F(Ω_C) = (dim(C) / dim(D)) • Ω_D` (so no counterexamples exist).
-/

namespace OMA.S_mo_217681

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ExactPairing HasRightDual

universe u v

/-- Isomorphism equivalence relation on simple objects of a category with zero morphisms. -/
def simpleIsoSetoid (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    Setoid {X : C // Simple X} where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv :=
    ⟨fun X => ⟨Iso.refl X.1⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The type of isomorphism classes of simple objects of `C`. -/
abbrev Irr (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Type u :=
  Quotient (simpleIsoSetoid C)

/-- A fusion category over `ℂ`: a `ℂ`-linear abelian rigid monoidal category with
finite-dimensional Hom-spaces, simple monoidal unit, semisimplicity (every object admits a
finite biproduct decomposition into simple objects), and finitely many isomorphism classes
of simple objects. -/
class IsFusionCategory (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] :
    Prop where
  hom_finite : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)
  simple_unit : Simple (𝟙_ C)
  semisimple : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (ι : ∀ i, S i ⟶ X) (π : ∀ i, X ⟶ S i),
    (∀ i, Simple (S i)) ∧
    (∀ i, ι i ≫ π i = 𝟙 (S i)) ∧
    (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
    ∑ i : Fin n, π i ≫ ι i = 𝟙 X
  finite_irr : Finite (Irr C)

/-- Canonical double-dual comparison morphism for a tensor product. -/
noncomputable def doubleRightDualTensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (X Y : C) : ((X ⊗ Y)ᘁ)ᘁ ⟶ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ :=
  ((rightDualTensorIso X Y).inv)ᘁ ≫ (rightDualTensorIso (Yᘁ) (Xᘁ)).hom

/-- A pivotal structure on a rigid monoidal category `C`: a monoidal natural isomorphism
`j : 𝟭 C ≅ (-ᘁ)ᘁ` (unit compatibility follows automatically from naturality and tensor
compatibility). -/
structure PivotalStructure (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] where
  j : ∀ X : C, X ≅ (Xᘁ)ᘁ
  j_natural : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (j Y).hom = (j X).hom ≫ (fᘁ)ᘁ
  j_tensor : ∀ X Y : C,
    (j (X ⊗ Y)).hom ≫ doubleRightDualTensorHom X Y = (j X).hom ⊗ₘ (j Y).hom

/-- The left pivotal trace `tr^L(f) : 𝟙_ C ⟶ 𝟙_ C` of an endomorphism `f : X ⟶ X`. -/
noncomputable def pivotalLeftTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (P : PivotalStructure C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ f ≫ ε_ X (Xᘁ)

/-- The right pivotal trace `tr^R(f) : 𝟙_ C ⟶ 𝟙_ C` of an endomorphism `f : X ⟶ X`. -/
noncomputable def pivotalRightTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] (P : PivotalStructure C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ) ≫ f ▷ (Xᘁ) ≫ (P.j X).hom ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)

/-- A pivotal structure is spherical if left and right pivotal traces coincide on all
endomorphisms. -/
def IsSpherical {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (P : PivotalStructure C) : Prop :=
  ∀ (X : C) (f : X ⟶ X), pivotalLeftTrace P f = pivotalRightTrace P f

/-- The scalar `c ∈ ℂ` corresponding to `f : 𝟙_ C ⟶ 𝟙_ C` when `End(𝟙_ C) ≅ ℂ`. -/
noncomputable def unitScalar {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] (f : 𝟙_ C ⟶ 𝟙_ C) : ℂ :=
  Classical.epsilon fun c : ℂ => f = c • 𝟙 (𝟙_ C)

/-- The categorical (left pivotal) dimension of an object `X : C`. -/
noncomputable def catDim {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RigidCategory C] (P : PivotalStructure C) (X : C) : ℂ :=
  unitScalar (pivotalLeftTrace P (𝟙 X))

/-- The global categorical dimension `dim(C) = ∑_{X ∈ Irr(C)} dim_C(X)^2`. -/
noncomputable def globalDim {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [hC : IsFusionCategory C] (P : PivotalStructure C) : ℂ :=
  @Finset.sum (Irr C) ℂ _ (@Fintype.elems (Irr C) (@Fintype.ofFinite (Irr C) hC.finite_irr))
    (fun S => (catDim P S.out.1) ^ 2)

/-- Canonical dual comparison morphism `F(Xᘁ) ⟶ (F X)ᘁ` of a monoidal functor `F`. -/
noncomputable def mapRightDualHom {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) : F.obj (Xᘁ) ⟶ (F.obj X)ᘁ :=
  (ρ_ (F.obj (Xᘁ))).inv ≫
    F.obj (Xᘁ) ◁ η_ (F.obj X) ((F.obj X)ᘁ) ≫
    (α_ (F.obj (Xᘁ)) (F.obj X) ((F.obj X)ᘁ)).inv ≫
    ((Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F) ▷
      ((F.obj X)ᘁ)) ≫
    (λ_ ((F.obj X)ᘁ)).hom

/-- Canonical inverse dual comparison morphism `(F X)ᘁ ⟶ F(Xᘁ)` of a monoidal functor `F`. -/
noncomputable def mapRightDualInv {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) : (F.obj X)ᘁ ⟶ F.obj (Xᘁ) :=
  (ρ_ ((F.obj X)ᘁ)).inv ≫
    ((F.obj X)ᘁ) ◁ (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫
      Functor.OplaxMonoidal.δ F X (Xᘁ)) ≫
    (α_ ((F.obj X)ᘁ) (F.obj X) (F.obj (Xᘁ))).inv ≫
    ε_ (F.obj X) ((F.obj X)ᘁ) ▷ F.obj (Xᘁ) ≫
    (λ_ (F.obj (Xᘁ))).hom

/-- Canonical double-dual comparison morphism `F((Xᘁ)ᘁ) ⟶ ((F X)ᘁ)ᘁ`. -/
noncomputable def mapDoubleRightDualHom {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) : F.obj ((Xᘁ)ᘁ) ⟶ ((F.obj X)ᘁ)ᘁ :=
  mapRightDualHom F (Xᘁ) ≫ (mapRightDualInv F X)ᘁ

/-- A monoidal functor `F : C ⥤ D` between pivotal categories is pivotal if it commutes
with the pivotal structures via `mapDoubleRightDualHom`. -/
def IsPivotalFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
    (P_C : PivotalStructure C) (P_D : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∀ X : C, F.map (P_C.j X).hom ≫ mapDoubleRightDualHom F X = (P_D.j (F.obj X)).hom

/-- A functor `F : C ⥤ D` is dominant (surjective) if every object `Y : D` embeds as a
subobject of `F.obj X` for some `X : C`. -/
def IsDominant {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D) : Prop :=
  ∀ Y : D, ∃ (X : C) (ι : Y ⟶ F.obj X), Mono ι

/-- The coefficient of `T ∈ Irr(D)` in `F(Ω_C) = ∑_{S ∈ Irr(C)} dim_C(S) • [F(S)]`. -/
noncomputable def mapRegularCoeff {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [hC : IsFusionCategory C]
    [Abelian D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
    [RigidCategory D] [IsFusionCategory D]
    (P_C : PivotalStructure C) (F : C ⥤ D) (T : Irr D) : ℂ :=
  @Finset.sum (Irr C) ℂ _ (@Fintype.elems (Irr C) (@Fintype.ofFinite (Irr C) hC.finite_irr))
    (fun S => catDim P_C S.out.1 * (Module.finrank ℂ (T.out.1 ⟶ F.obj S.out.1) : ℂ))

/-- Every dominant pivotal `ℂ`-linear monoidal functor `F : C ⥤ D` between spherical fusion
categories over `ℂ` satisfies `dim(D) ≠ 0` and maps the categorical regular object `Ω_C` to
`(dim(C) / dim(D)) • Ω_D`. -/
theorem main :
    ∀ (C D : Type u) [Category.{v} C] [Category.{v} D]
      [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
      [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory C]
      [Abelian D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D]
      [MonoidalLinear ℂ D] [RigidCategory D] [IsFusionCategory D]
      (P_C : PivotalStructure C) (P_D : PivotalStructure D),
      IsSpherical P_C → IsSpherical P_D →
      ∀ (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ],
        IsDominant F → IsPivotalFunctor P_C P_D F →
        globalDim P_D ≠ 0 ∧
        ∀ T : Irr D,
          mapRegularCoeff P_C F T = (globalDim P_C / globalDim P_D) * catDim P_D T.out.1 := by
  sorry

end OMA.S_mo_217681
