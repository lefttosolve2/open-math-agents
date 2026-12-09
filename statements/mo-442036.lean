import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Intersection of Stein opens and Stein neighborhood bases

Source: https://mathoverflow.net/questions/442036 (Doug Liu, 2023)

Let `X` be a Stein manifold and `K` a compact subset of `X`. Consider the following three
conditions on `K`:
1. `K` admits an open neighborhood basis in `X` whose members are Stein;
2. `K = ⋂ j, V j` for a decreasing sequence `V₀ ⊇ V₁ ⊇ V₂ ⊇ ⋯` of Stein open subsets of `X`;
3. `K = ⋂ i, U i` for some family `{U i}_{i ∈ I}` of Stein open subsets of `X`.

Clearly (1) implies (2) and (2) implies (3). The question asks whether all three conditions are
equivalent.

## Formalization notes

* `IsSteinManifold n Y` formulates the standard definition of an `n`-dimensional Stein manifold
  (Hörmander, *An Introduction to Complex Analysis in Several Variables*, Definition 5.1.3): a
  Hausdorff, second-countable complex-analytic manifold `Y` modeled on `ℂ^n` (`Fin n → ℂ`) that
  is holomorphically convex (every compact `L ⊆ Y` has compact holomorphically convex hull
  `holoHull n L`), holomorphically separable, and admits `n` global holomorphic functions forming
  local coordinates (nonsingular complex differential) at every point.
* `IsSteinOpen n U` states that `U ⊆ X` is open and, endowed with its open-submanifold complex
  structure, satisfies `IsSteinManifold n`.
* `HasSteinNhdsBasis`, `IsDecreasingSteinOpenInter`, and `IsSteinOpenFamilyInter` encode
  conditions (1), (2), and (3), and `main` asserts their equivalence for every `n : ℕ`, every
  `n`-dimensional Stein manifold `X`, and every compact subset `K ⊆ X`.
-/

namespace OMA.S_mo_442036

open scoped Manifold ContDiff

universe u

/-- A function `f : Y → ℂ` on a space charted over `ℂ^n` is holomorphic if it is differentiable
as a morphism of complex manifolds. -/
def IsHolomorphic (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] (f : Y → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f

/-- The holomorphically convex hull `K̂_{𝒪(Y)}` of a subset `L ⊆ Y`: the set of points `y ∈ Y`
satisfying `‖f y‖ ≤ sup_{z ∈ L} ‖f z‖` for every global holomorphic function `f : Y → ℂ`. -/
def holoHull (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] (L : Set Y) : Set Y :=
  {y : Y | ∀ f : Y → ℂ, IsHolomorphic n f → ‖f y‖ ≤ sSup ((fun z => ‖f z‖) '' L)}

/-- A complex manifold `Y` of complex dimension `n` is a Stein manifold if it is Hausdorff,
second-countable, complex-analytic, holomorphically convex, holomorphically separable, and admits
global holomorphic local coordinates at every point. -/
structure IsSteinManifold (n : ℕ) (Y : Type u) [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] : Prop where
  t2 : T2Space Y
  secondCountable : SecondCountableTopology Y
  isManifold : IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y
  holoConvex : ∀ L : Set Y, IsCompact L → IsCompact (holoHull n L)
  holoSeparates : ∀ ⦃x y : Y⦄, x ≠ y → ∃ f : Y → ℂ, IsHolomorphic n f ∧ f x ≠ f y
  holoCoords : ∀ x : Y, ∃ f : Fin n → Y → ℂ,
    (∀ i : Fin n, IsHolomorphic n (f i)) ∧
    Function.Bijective
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun y i => f i y) x)

/-- A subset `U` of `X` is a Stein open subset if it is open and is a Stein manifold with its
induced open-submanifold complex structure. -/
def IsSteinOpen (n : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (U : Set X) : Prop :=
  ∃ hU : IsOpen U, IsSteinManifold n (TopologicalSpace.Opens.mk U hU)

/-- Condition 1: `K` admits an open neighborhood basis in `X` consisting of Stein open sets. -/
def HasSteinNhdsBasis (n : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (K : Set X) : Prop :=
  ∀ W : Set X, IsOpen W → K ⊆ W → ∃ U : Set X, IsSteinOpen n U ∧ K ⊆ U ∧ U ⊆ W

/-- Condition 2: `K` is the intersection of a decreasing sequence of Stein open subsets of `X`. -/
def IsDecreasingSteinOpenInter (n : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (K : Set X) : Prop :=
  ∃ V : ℕ → Set X, Antitone V ∧ (∀ j : ℕ, IsSteinOpen n (V j)) ∧ K = ⋂ j : ℕ, V j

/-- Condition 3: `K` is the intersection of some family of Stein open subsets of `X`. -/
def IsSteinOpenFamilyInter (n : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] (K : Set X) : Prop :=
  ∃ (I : Type u) (U : I → Set X), (∀ i : I, IsSteinOpen n (U i)) ∧ K = ⋂ i : I, U i

/-- For any compact subset `K` of a Stein manifold `X`, conditions (1), (2), and (3) are
equivalent. -/
theorem main :
    ∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X],
      IsSteinManifold n X → ∀ K : Set X, IsCompact K →
        (HasSteinNhdsBasis n K ↔ IsDecreasingSteinOpenInter n K) ∧
        (IsDecreasingSteinOpenInter n K ↔ IsSteinOpenFamilyInter n K) := by
  sorry

end OMA.S_mo_442036
