import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

open scoped Manifold

/-!
# MathOverflow 132419: Proper mapping between Stein manifolds

Source: https://mathoverflow.net/questions/132419

Let `b : X → Y` be a proper holomorphic mapping between two connected finite-dimensional Stein
manifolds `X` and `Y` (not assumed surjective, as clarified by the author in the comments). Each
fiber `b ⁻¹' {y}` is a compact analytic subset of the Stein manifold `X`, hence finite. Is the set
of fiber cardinalities `{ # (b ⁻¹' {y}) : y ∈ Y }` necessarily bounded above?

Stein manifolds are formalized via Hörmander's axioms (*An Introduction to Complex Analysis in
Several Variables*, Definition 5.1.3): Hausdorff, second-countable complex manifolds that are
holomorphically convex, holomorphically separable, and admit global holomorphic local coordinates
at every point.
-/

namespace OMA.S_mo_132419

/-- A global holomorphic function `f : X → ℂ` on a complex `n`-manifold `X`. -/
def IsHolomorphicFn (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (f : X → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f

/-- The holomorphically convex hull of a subset `K ⊆ X` with respect to global holomorphic
functions on `X`. -/
def holoHull (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (K : Set X) : Set X :=
  { x : X | ∀ f : X → ℂ, IsHolomorphicFn n f →
      ∀ C : ℝ, (∀ y ∈ K, ‖f y‖ ≤ C) → ‖f x‖ ≤ C }

/-- A Stein manifold of complex dimension `n` (Hörmander, Definition 5.1.3). -/
def IsSteinManifold (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X] : Prop :=
  T2Space X ∧
  SecondCountableTopology X ∧
  IsManifold 𝓘(ℂ, Fin n → ℂ) ⊤ X ∧
  (∀ K : Set X, IsCompact K → IsCompact (holoHull n K)) ∧
  (∀ x y : X, x ≠ y → ∃ f : X → ℂ, IsHolomorphicFn n f ∧ f x ≠ f y) ∧
  (∀ x : X, ∃ f : Fin n → X → ℂ, (∀ i, IsHolomorphicFn n (f i)) ∧
      Function.Bijective
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun y i => f i y) x))

theorem main :
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      ∀ (X Y : Type)
        [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
        [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y],
        ConnectedSpace X →
        ConnectedSpace Y →
        IsSteinManifold m X →
        IsSteinManifold n Y →
        ∀ b : X → Y,
          MDifferentiable 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) b →
          IsProperMap b →
          ∃ M : ℕ, ∀ y : Y, (b ⁻¹' {y}).ncard ≤ M := by
  sorry

end OMA.S_mo_132419
