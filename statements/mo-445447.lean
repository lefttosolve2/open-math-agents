import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

open CategoryTheory Limits AlgebraicGeometry Opposite

/-!
# Derived category and resolution of singularities

Source: https://mathoverflow.net/questions/445447
Author: user45397 (2023-04-24)

Let `(X, x)` be an isolated Gorenstein singularity of dimension at least `2` (over `ℂ`) and
`f : Y ⟶ X` be a resolution of singularities. Let `E₁, E₂` be two distinct irreducible
components of the exceptional divisor and `C, D ⊂ Y` be two smooth curves intersecting `E₁, E₂`,
respectively, at exactly one point and not intersecting any other irreducible component of the
exceptional divisor. This asks whether it is possible that the derived pushforwards `Rf_* O_C`
and `Rf_* O_D` define isomorphic objects in the bounded derived category `D^b(X)`.
-/

namespace OMA.S_mo_445447

/-- A commutative ring `A` is a Gorenstein local ring if it is a Noetherian local ring of
finite self-injective dimension (Matsumura, *Commutative Ring Theory*, Theorem 18.1). -/
def IsGorensteinLocalRing (A : Type) [CommRing A] : Prop :=
  IsLocalRing A ∧ IsNoetherianRing A ∧
    ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of A A) n

/-- A pair `(X, x)` with structure morphism `pX : X ⟶ Spec ℂ` is an isolated Gorenstein
singularity of dimension at least `2` if `X` is a separated integral finite-type `ℂ`-scheme,
`x` is a closed point whose local ring `O_{X, x}` has Krull dimension at least `2`, is
Gorenstein, and is not regular, and every other point `p ≠ x` has regular local ring
`O_{X, p}`. -/
def IsIsolatedGorensteinSingularity {X : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ)) (x : X) :
    Prop :=
  LocallyOfFiniteType pX ∧
    IsSeparated pX ∧
    CompactSpace X ∧
    IsIntegral X ∧
    IsClosed ({x} : Set X) ∧
    (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) ∧
    IsGorensteinLocalRing (X.presheaf.stalk x) ∧
    ¬ IsRegularLocalRing (X.presheaf.stalk x) ∧
    ∀ p : X, p ≠ x → IsRegularLocalRing (X.presheaf.stalk p)

/-- A morphism `f : Y ⟶ X` of `ℂ`-schemes is a resolution of singularities of an isolated
singularity `(X, x)` if `Y` is a smooth integral `ℂ`-scheme (with all stalks regular local
rings), `f` is proper and surjective, the complement of `f⁻¹({x})` is dense in `Y`, and `f`
restricts to an isomorphism over every open subscheme of `X` avoiding `x` (in particular over
the regular locus `X \ {x}`). -/
def IsResolutionOfSingularities {X Y : Scheme.{0}} (pX : X ⟶ Spec (.of ℂ))
    (pY : Y ⟶ Spec (.of ℂ)) (x : X) (f : Y ⟶ X) : Prop :=
  f ≫ pX = pY ∧
    IsIntegral Y ∧
    Smooth pY ∧
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) ∧
    IsProper f ∧
    Function.Surjective f.base ∧
    Dense ((f.base ⁻¹' ({x} : Set X))ᶜ) ∧
    ∀ U : X.Opens, x ∉ (U : Set X) → IsIso (f ∣_ U)

/-- The exceptional locus of a scheme morphism `f : Y ⟶ X`: the set of points `y ∈ Y` at
which `f` is not a local isomorphism. -/
def exceptionalLocus {X Y : Scheme.{0}} (f : Y ⟶ X) : Set Y :=
  {y : Y | ¬ ∃ (V : Y.Opens) (U : X.Opens) (hVU : V ≤ f ⁻¹ᵁ U),
    y ∈ (V : Set Y) ∧ IsIso (f.resLE U V hVU)}

/-- An irreducible component of the exceptional divisor of `f : Y ⟶ X` (an `f`-exceptional
prime divisor): an irreducible closed subset `E ⊆ Y` of codimension `1` (its generic point `η`
has `dim O_{Y, η} = 1`) contained in `exceptionalLocus f`. -/
def IsExceptionalDivisorComponent {X Y : Scheme.{0}} (f : Y ⟶ X) (E : Set Y) : Prop :=
  IsClosed E ∧
    IsIrreducible E ∧
    (∃ η : Y, IsGenericPoint η E ∧ ringKrullDim (Y.presheaf.stalk η) = 1) ∧
    E ⊆ exceptionalLocus f

/-- A closed immersion `iC : C ⟶ Y` represents a smooth curve `C ⊂ Y` over `ℂ` if `iC` is a
closed immersion and `C` is an integral `ℂ`-scheme smooth of relative dimension `1` over
`Spec ℂ`. -/
def IsSmoothClosedCurve {Y : Scheme.{0}} (pY : Y ⟶ Spec (.of ℂ)) {C : Scheme.{0}}
    (iC : C ⟶ Y) : Prop :=
  IsClosedImmersion iC ∧
    IsIntegral C ∧
    SmoothOfRelativeDimension 1 (iC ≫ pY)

/-- The structure sheaf `O_C` of a closed subscheme `iC : C ⟶ Y`, viewed as an `O_Y`-module
via direct image along `iC`. -/
noncomputable def subschemeStructureSheaf {Y C : Scheme.{0}} (iC : C ⟶ Y) : Y.Modules :=
  (Scheme.Modules.pushforward iC).obj (SheafOfModules.unit C.ringCatSheaf)

/-- The bounded derived category `D^b(X)` of coherent `O_X`-modules on a locally Noetherian
scheme `X`, realized as the full subcategory of `DerivedCategory.Bounded X.Modules` consisting
of bounded complexes whose cohomology sheaves are all quasi-coherent of finite presentation. -/
def BoundedDerivedCoh (X : Scheme.{0}) : Type 1 :=
  letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
  ObjectProperty.FullSubcategory (fun K : DerivedCategory.Bounded X.Modules =>
    ∀ n : ℤ, SheafOfModules.IsFinitePresentation.{0}
      ((DerivedCategory.homologyFunctor X.Modules n).obj (DerivedCategory.Bounded.ι.obj K)))

/-- Canonical category structure on `BoundedDerivedCoh X`. -/
noncomputable instance instCategoryBoundedDerivedCoh (X : Scheme.{0}) :
    Category (BoundedDerivedCoh X) :=
  letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
  ObjectProperty.FullSubcategory.category _

/-- The embedding of `D^b(X)` into the full derived category `D(O_X)`. -/
noncomputable def boundedDerivedCohToDerived (X : Scheme.{0}) :
    letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
    BoundedDerivedCoh X ⥤ DerivedCategory X.Modules :=
  letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
  ObjectProperty.ι _ ⋙ DerivedCategory.Bounded.ι

/-- The total right derived direct image `Rf_* F` in `D(O_X)` of an `O_Y`-module `F` along
`f : Y ⟶ X`. -/
noncomputable def derivedPushforward {X Y : Scheme.{0}} (f : Y ⟶ X)
    [EnoughInjectives Y.Modules] (F : Y.Modules) :
    letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
    DerivedCategory X.Modules :=
  letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
  letI : HasDerivedCategory.{1} Y.Modules := HasDerivedCategory.standard Y.Modules
  DerivedCategory.Plus.ι.obj
    ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor Y.Modules 0).obj F))

/-- There exist an isolated Gorenstein singularity `(X, x)` of dimension at least `2` over
`ℂ`, a resolution of singularities `f : Y ⟶ X`, two distinct irreducible components `E₁, E₂`
of the exceptional divisor of `f`, and two smooth curves `C, D ⊂ Y` intersecting `E₁, E₂`,
respectively, at exactly one point and not intersecting any other irreducible component of the
exceptional divisor, such that the derived pushforwards of `O_C` and `O_D` along `f` define
isomorphic objects in the bounded derived category `D^b(X)`. -/
theorem main :
    ∃ (X Y : Scheme.{0}) (pX : X ⟶ Spec (.of ℂ)) (pY : Y ⟶ Spec (.of ℂ))
      (x : X) (f : Y ⟶ X) (_ : EnoughInjectives Y.Modules)
      (E₁ E₂ : Set Y) (C D : Scheme.{0}) (iC : C ⟶ Y) (iD : D ⟶ Y),
      IsIsolatedGorensteinSingularity pX x ∧
      IsResolutionOfSingularities pX pY x f ∧
      IsExceptionalDivisorComponent f E₁ ∧
      IsExceptionalDivisorComponent f E₂ ∧
      E₁ ≠ E₂ ∧
      IsSmoothClosedCurve pY iC ∧
      IsSmoothClosedCurve pY iD ∧
      Set.range iC.base ≠ Set.range iD.base ∧
      (∃! y : Y, y ∈ Set.range iC.base ∧ y ∈ E₁) ∧
      (∀ E : Set Y, IsExceptionalDivisorComponent f E → E ≠ E₁ →
        Disjoint (Set.range iC.base) E) ∧
      (∃! y : Y, y ∈ Set.range iD.base ∧ y ∈ E₂) ∧
      (∀ E : Set Y, IsExceptionalDivisorComponent f E → E ≠ E₂ →
        Disjoint (Set.range iD.base) E) ∧
      letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
      ∃ FC FD : BoundedDerivedCoh X,
        Nonempty ((boundedDerivedCohToDerived X).obj FC ≅
          derivedPushforward f (subschemeStructureSheaf iC)) ∧
        Nonempty ((boundedDerivedCohToDerived X).obj FD ≅
          derivedPushforward f (subschemeStructureSheaf iD)) ∧
        Nonempty (FC ≅ FD) := by
  sorry

end OMA.S_mo_445447
