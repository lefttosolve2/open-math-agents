import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Yoneda

/-!
# Flat and injective quasi-coherent sheaves

Source: https://mathoverflow.net/questions/165722
-/

namespace OMA.S_mo_165722

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A scheme `X` is semi-separated if the intersection of any two affine open
subsets of `X` is affine. -/
def IsSemiSeparated (X : Scheme.{u}) : Prop :=
  ∀ U V : X.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V)

/-- The category of quasi-coherent sheaves of `𝒪_X`-modules on a scheme `X`. -/
abbrev Qcoh (X : Scheme.{u}) :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

/-- A pair of composable morphisms `f : A ⟶ B` and `g : B ⟶ C` in `Qcoh(X)` forms
a short exact sequence `0 → A → B → C → 0` of quasi-coherent sheaves. -/
def IsQcohShortExact {X : Scheme.{u}} {A B C : Qcoh X}
    (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  ∃ hfg : f.hom ≫ g.hom = 0, (ShortComplex.mk f.hom g.hom hfg).ShortExact

/-- A short exact sequence `0 → A → B → C → 0` in `Qcoh(X)` is (categorical) pure
exact if `0 → Hom(P, A) → Hom(P, B) → Hom(P, C) → 0` is exact for every finitely
presented quasi-coherent sheaf `P`. -/
def IsCategoricalPureExact {X : Scheme.{u}} {A B C : Qcoh X}
    (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  IsQcohShortExact f g ∧
    ∀ P : Qcoh X, P.obj.IsFinitePresentation →
      Function.Injective (fun α : P ⟶ A => α ≫ f) ∧
      (∀ β : P ⟶ B, β ≫ g = 0 ↔ ∃ α : P ⟶ A, α ≫ f = β) ∧
      Function.Surjective (fun β : P ⟶ B => β ≫ g)

/-- A quasi-coherent sheaf `C` is (categorical) flat if every short exact sequence
`0 → A → B → C → 0` in `Qcoh(X)` is categorical pure exact. -/
def IsCategoricalFlat {X : Scheme.{u}} (C : Qcoh X) : Prop :=
  ∀ ⦃A B : Qcoh X⦄ (f : A ⟶ B) (g : B ⟶ C),
    IsQcohShortExact f g → IsCategoricalPureExact f g

/-- A quasi-coherent sheaf `A` is Fp-injective if every short exact sequence
`0 → A → B → C → 0` in `Qcoh(X)` is categorical pure exact. -/
def IsFpInjective {X : Scheme.{u}} (A : Qcoh X) : Prop :=
  ∀ ⦃B C : Qcoh X⦄ (f : A ⟶ B) (g : B ⟶ C),
    IsQcohShortExact f g → IsCategoricalPureExact f g

/-- An object `E` of `Qcoh(X)` is an injective cogenerator if `E` is injective in
`Qcoh(X)` and every nonzero `G` in `Qcoh(X)` admits a nonzero morphism `G ⟶ E`. -/
def IsInjectiveCogenerator {X : Scheme.{u}} (E : Qcoh X) : Prop :=
  Injective E ∧ ∀ G : Qcoh X, ¬ IsZero G → ∃ φ : G ⟶ E, φ ≠ 0

/-- The functor `G ↦ G ⊗_{𝒪_X} F` from `Qcoh(X)` to `X.Modules`, obtained by
sheafifying the presheaf tensor product with `F`. -/
noncomputable def tensorRightQcoh {X : Scheme.{u}} (F : Qcoh X) :
    Qcoh X ⥤ X.Modules :=
  let sh : PresheafOfModules.{u} X.ringCatSheaf.obj ⥤
      SheafOfModules.{u} X.ringCatSheaf :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let tr : PresheafOfModules.{u} X.ringCatSheaf.obj ⥤
      PresheafOfModules.{u} X.ringCatSheaf.obj :=
    MonoidalCategory.tensorRight
      (C := PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) F.obj.val
  ObjectProperty.ι _ ⋙ SheafOfModules.forget X.ringCatSheaf ⋙ tr ⋙ sh

/-- A quasi-coherent sheaf `Fstar` is the quasi-coherent internal Hom
`F* = ℋom_qc(F, E)` in `Qcoh(X)` if it represents the functor
`G ↦ Hom(G ⊗_{𝒪_X} F, E)` on `Qcoh(X)`. -/
def IsInternalHomQcoh {X : Scheme.{u}} (F E Fstar : Qcoh X) : Prop :=
  Nonempty (yoneda.obj Fstar ≅ (tensorRightQcoh F).op ⋙ yoneda.obj E.obj)

/-- Is it true that for every quasi-compact semi-separated scheme `X`, every
injective cogenerator `E` of `Qcoh(X)`, and every quasi-coherent sheaf `F` on `X`,
`F` is categorical flat if and only if `F* = ℋom_qc(F, E)` is Fp-injective? -/
theorem main :
    ∀ (X : Scheme.{u}) [CompactSpace X], IsSemiSeparated X →
      ∀ (E : Qcoh X), IsInjectiveCogenerator E →
        ∀ (F Fstar : Qcoh X), IsInternalHomQcoh F E Fstar →
          (IsCategoricalFlat F ↔ IsFpInjective Fstar) := by
  sorry

end OMA.S_mo_165722
