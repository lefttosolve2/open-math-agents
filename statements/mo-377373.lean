import Mathlib

/-!
# Sufficient conditions for a map `φ : M(A) → M(B)` to have strictly closed image

Source: https://mathoverflow.net/questions/377373
Author: user167952

Let `A` and `B` be complex `C*`-algebras with multiplier algebras `M(A)` and `M(B)`. Call a linear
map `φ : M(A) → M(B)` strict if it is norm-continuous and strictly continuous on norm-bounded
subsets of `M(A)`. The post asks whether `φ` has strictly closed image in `M(B)` in the following
three situations:
(1) `φ` is a strict `⋆`-morphism `M(A) → M(B)`;
(2) `φ` arises as the unique strict linear extension of a strict linear map `A → M(B)`;
(3) `φ` arises as the unique strict linear extension of a strict injective linear map `A ↪ M(B)`.

We represent (not necessarily unital) complex `C*`-algebras by `NonUnitalCStarAlgebra` and their
multiplier algebras by Mathlib's double-centralizer `C*`-algebra `𝓜(ℂ, A)` (`DoubleCentralizer`),
with canonical embedding `DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A)`. The strict topology on `𝓜(ℂ, A)`
is the locally convex topology induced by the left and right multiplication maps `x ↦ x.fst a` and
`x ↦ x.snd a` (`a ∈ A`), and `A` carries the subspace strict topology pulled back along
`DoubleCentralizer.coe ℂ`. `main` states the disjunction of (1), (2), and (3), so that a proof
shows at least one of the three conditions suffices while a disproof refutes all three
simultaneously.
-/

namespace OMA.S_mo_377373

open scoped MultiplierAlgebra

/-- Left and right action evaluation `x ↦ (a ↦ (x a, a x))` defining the strict topology. -/
noncomputable def strictEval (A : Type 0) [NonUnitalCStarAlgebra A] : 𝓜(ℂ, A) → (A → A × A) :=
  fun x a => (x.fst a, x.snd a)

/-- The strict topology on the multiplier algebra `𝓜(ℂ, A)`. -/
noncomputable abbrev strictTopology (A : Type 0) [NonUnitalCStarAlgebra A] :
    TopologicalSpace 𝓜(ℂ, A) :=
  TopologicalSpace.induced (strictEval A) inferInstance

/-- The induced strict topology on `A` pulled back along `A ↪ 𝓜(ℂ, A)`. -/
noncomputable abbrev strictTopologyBase (A : Type 0) [NonUnitalCStarAlgebra A] :
    TopologicalSpace A :=
  TopologicalSpace.induced (DoubleCentralizer.coe ℂ : A → 𝓜(ℂ, A)) (strictTopology A)

/-- A subset of `𝓜(ℂ, B)` is strictly closed if it is closed in `strictTopology B`. -/
def IsStrictlyClosed {B : Type 0} [NonUnitalCStarAlgebra B] (S : Set 𝓜(ℂ, B)) : Prop :=
  @IsClosed 𝓜(ℂ, B) (strictTopology B) S

/-- A linear map `φ : 𝓜(ℂ, A) → 𝓜(ℂ, B)` is strict if it is norm-continuous and strictly
continuous on every norm-bounded subset of `𝓜(ℂ, A)`. -/
def IsStrictMap {A B : Type 0} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B)) : Prop :=
  Continuous φ ∧
    ∀ E : Set 𝓜(ℂ, A), Bornology.IsBounded E →
      @Continuous E 𝓜(ℂ, B)
        (@instTopologicalSpaceSubtype 𝓜(ℂ, A) (· ∈ E) (strictTopology A))
        (strictTopology B) (fun x : E => φ x.val)

/-- A linear map `φ₀ : A → 𝓜(ℂ, B)` is strict if it is norm-continuous and strictly continuous on
every norm-bounded subset of `A`. -/
def IsStrictBaseMap {A B : Type 0} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ₀ : A →ₗ[ℂ] 𝓜(ℂ, B)) : Prop :=
  Continuous φ₀ ∧
    ∀ E : Set A, Bornology.IsBounded E →
      @Continuous E 𝓜(ℂ, B)
        (@instTopologicalSpaceSubtype A (· ∈ E) (strictTopologyBase A))
        (strictTopology B) (fun x : E => φ₀ x.val)

/-- `φ : 𝓜(ℂ, A) → 𝓜(ℂ, B)` is the unique strict linear extension of `φ₀ : A → 𝓜(ℂ, B)`. -/
def IsUniqueStrictExtension {A B : Type 0} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ₀ : A →ₗ[ℂ] 𝓜(ℂ, B)) (φ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B)) : Prop :=
  IsStrictMap φ ∧
    (∀ a : A, φ (a : 𝓜(ℂ, A)) = φ₀ a) ∧
    ∀ ψ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B), IsStrictMap ψ →
      (∀ a : A, ψ (a : 𝓜(ℂ, A)) = φ₀ a) → ψ = φ

/-- Condition (1): every strict `⋆`-morphism `𝓜(ℂ, A) → 𝓜(ℂ, B)` has strictly closed image. -/
def Condition1Suffices : Prop :=
  ∀ (A B : Type 0) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] 𝓜(ℂ, B)),
    IsStrictMap (φ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B)) → IsStrictlyClosed (Set.range φ)

/-- Condition (2): the unique strict linear extension of every strict linear map `A → 𝓜(ℂ, B)` has
strictly closed image. -/
def Condition2Suffices : Prop :=
  ∀ (A B : Type 0) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ₀ : A →ₗ[ℂ] 𝓜(ℂ, B)) (φ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B)),
    IsStrictBaseMap φ₀ → IsUniqueStrictExtension φ₀ φ → IsStrictlyClosed (Set.range φ)

/-- Condition (3): the unique strict linear extension of every strict injective linear map
`A ↪ 𝓜(ℂ, B)` has strictly closed image. -/
def Condition3Suffices : Prop :=
  ∀ (A B : Type 0) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ₀ : A →ₗ[ℂ] 𝓜(ℂ, B)) (φ : 𝓜(ℂ, A) →ₗ[ℂ] 𝓜(ℂ, B)),
    Function.Injective φ₀ → IsStrictBaseMap φ₀ → IsUniqueStrictExtension φ₀ φ →
    IsStrictlyClosed (Set.range φ)

theorem main : Condition1Suffices ∨ Condition2Suffices ∨ Condition3Suffices := by
  sorry

end OMA.S_mo_377373
