import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# MathOverflow 354079: Extended cyclotomic criterion for unitary categorification

Asked by Sebastien Palcoux (https://mathoverflow.net/questions/354079):

For a complex unitary fusion category whose Grothendieck ring is commutative, every eigenvalue of
every fusion matrix is a cyclotomic integer (equivalently, by the Kronecker-Weber theorem, the
Galois group of the characteristic polynomial of every fusion matrix over `ℚ` is abelian). Are all
the eigenvalues of every fusion matrix of a complex unitary fusion category also cyclotomic
integers when the Grothendieck ring is noncommutative?
-/

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

namespace OMA.S_mo_354079

/-- A finite complete irredundant family of simple objects in a category with finite biproducts:
each `obj i` is simple, distinct indices give non-isomorphic objects, and every object is
isomorphic to a finite biproduct of objects from the family. -/
structure SimpleBasis (C : Type) [Category.{0} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]
    (I : Type) where
  obj : I → C
  simple : ∀ i : I, Simple (obj i)
  pairwise_noniso : ∀ i j : I, Nonempty (obj i ≅ obj j) → i = j
  exhausts : ∀ X : C, ∃ (n : ℕ) (f : Fin n → I), Nonempty (X ≅ ⨁ fun k => obj (f k))

/-- A complex unitary fusion category: a `ℂ`-linear abelian semisimple rigid monoidal category with
finite-dimensional morphism spaces, finitely many isomorphism classes of simple objects, simple
tensor unit, a `C*`-category dagger and norm structure (including positivity of `f† ≫ f`), unitary
monoidal structure maps, and solutions of the standard conjugate equations for every object. -/
class UnitaryFusionCategory (C : Type) [Category.{0} C] [Abelian C] [HasFiniteBiproducts C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] where
  hom_finiteDimensional : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)
  simple_tensorUnit : Simple (𝟙_ C)
  hasSimpleBasis : ∃ (I : Type) (_ : Fintype I), Nonempty (SimpleBasis C I)
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  dagger_id : ∀ X : C, dagger (𝟙 X) = 𝟙 X
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f
  dagger_add : ∀ {X Y : C} (f g : X ⟶ Y), dagger (f + g) = dagger f + dagger g
  dagger_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), dagger (c • f) = star c • dagger f
  homNorm : ∀ {X Y : C}, (X ⟶ Y) → ℝ
  homNorm_nonneg : ∀ {X Y : C} (f : X ⟶ Y), 0 ≤ homNorm f
  homNorm_eq_zero : ∀ {X Y : C} (f : X ⟶ Y), homNorm f = 0 ↔ f = 0
  homNorm_add_le : ∀ {X Y : C} (f g : X ⟶ Y), homNorm (f + g) ≤ homNorm f + homNorm g
  homNorm_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), homNorm (c • f) = ‖c‖ * homNorm f
  homNorm_comp_le : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    homNorm (f ≫ g) ≤ homNorm f * homNorm g
  homNorm_comp_dagger_self : ∀ {X Y : C} (f : X ⟶ Y),
    homNorm (f ≫ dagger f) = homNorm f ^ 2
  comp_dagger_self_pos : ∀ {X Y : C} (f : X ⟶ Y),
    ∃ g : X ⟶ X, dagger g = g ∧ f ≫ dagger f = g ≫ dagger g
  dagger_tensorHom : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  associator_unitary : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  leftUnitor_unitary : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv
  rightUnitor_unitary : ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv
  unitary_dual : ∀ X : C, ∃ (Y : C) (r : 𝟙_ C ⟶ X ⊗ Y) (rbar : 𝟙_ C ⟶ Y ⊗ X),
    r ▷ X ≫ (α_ X Y X).hom ≫ X ◁ dagger rbar = (λ_ X).hom ≫ (ρ_ X).inv ∧
    rbar ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ dagger r = (λ_ Y).hom ≫ (ρ_ Y).inv

/-- The fusion multiplicity `N_{i, j}^k = dim_ℂ Hom(X_k, X_i ⊗ X_j)`. -/
noncomputable def fusionMultiplicity {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] [MonoidalCategory C] {I : Type} (S : SimpleBasis C I)
    (i j k : I) : ℕ :=
  Module.finrank ℂ (S.obj k ⟶ S.obj i ⊗ S.obj j)

/-- The fusion matrix `M_i` of the simple object `X_i`, with `(j, k)`-entry `N_{i, j}^k`. -/
noncomputable def fusionMatrix (R : Type*) [Semiring R] {C : Type} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [HasFiniteBiproducts C] [MonoidalCategory C] {I : Type}
    (S : SimpleBasis C I) (i : I) : Matrix I I R :=
  fun j k => (fusionMultiplicity S i j k : R)

/-- The Grothendieck ring of `C` is noncommutative: `N_{i, j}^k ≠ N_{j, i}^k` for some `i, j, k`. -/
def HasNoncommutativeGrothendieckRing {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] [MonoidalCategory C] {I : Type} (S : SimpleBasis C I) : Prop :=
  ∃ i j k : I, fusionMultiplicity S i j k ≠ fusionMultiplicity S j i k

/-- A complex number is a cyclotomic integer if it is an algebraic integer belonging to the `n`-th
cyclotomic field `ℚ(ζ_n) ⊆ ℂ` for some `n ≥ 1`. -/
def IsCyclotomicInteger (z : ℂ) : Prop :=
  IsIntegral ℤ z ∧ ∃ n : ℕ, 0 < n ∧ z ∈ IntermediateField.adjoin ℚ {ζ : ℂ | ζ ^ n = 1}

/-- Are all eigenvalues of every fusion matrix of a complex unitary fusion category with
noncommutative Grothendieck ring cyclotomic integers? -/
theorem main :
    ∀ (C : Type) [Category.{0} C] [Abelian C] [HasFiniteBiproducts C] [Linear ℂ C]
      [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
      [RigidCategory C] [UnitaryFusionCategory C]
      (I : Type) [Fintype I] [DecidableEq I] (S : SimpleBasis C I),
      HasNoncommutativeGrothendieckRing S →
      ∀ (i : I) (μ : ℂ),
        Module.End.HasEigenvalue (Matrix.toLin' (fusionMatrix ℂ S i)) μ →
        IsCyclotomicInteger μ := by
  sorry

end OMA.S_mo_354079
