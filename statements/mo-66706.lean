import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Planar mappings that preserve elliptic measure

Source: https://mathoverflow.net/questions/66706

Given two bounded simply connected Jordan domains `D₁, D₂ ⊂ ℝ²` and a constant-coefficient
uniformly elliptic operator `L u = Δ u + α · ∇ u` (for `α ∈ ℝ²`), does there always exist a
homeomorphism `f : closure D₁ ≃ₜ closure D₂` restricting to a bijection `D₁ → D₂` that preserves
the `L`-elliptic (`L`-harmonic) measure, i.e., `ω(x, E; D₁) = ω(f x, f '' E; D₂)` for every
`x ∈ closure D₁` and every Borel set `E ⊆ ∂D₁`?

For the Laplacian (`α = 0`), Carathéodory's theorem gives an affirmative answer via conformal
mappings. For a general constant drift `α ∈ ℝ²`, MathOverflow 66706 asks whether such
elliptic-measure-preserving generalized conformal mappings exist (and what first-order
Cauchy-Riemann type system they satisfy). Omitting the unspecified first-order PDE clause from
the conclusion of `main` ensures that refuting `main` rules out even mere homeomorphisms preserving
`L`-elliptic measure, a fortiori any generalized conformal mapping satisfying a first-order
system.
-/

namespace OMA.S_mo_66706

open MeasureTheory

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- First-order partial derivative of `u : Plane → ℝ` in coordinate direction `i : Fin 2`. -/
noncomputable def partialDeriv (i : Fin 2) (u : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The Euclidean Laplacian `Δ u = ∂₀² u + ∂₁² u` on `Plane`. -/
noncomputable def laplacian (u : Plane → ℝ) (x : Plane) : ℝ :=
  partialDeriv 0 (partialDeriv 0 u) x + partialDeriv 1 (partialDeriv 1 u) x

/-- The constant-drift elliptic operator `L u = Δ u + α · ∇ u` on `Plane`. -/
noncomputable def driftLaplacian (α : Plane) (u : Plane → ℝ) (x : Plane) : ℝ :=
  laplacian u x + (α 0 * partialDeriv 0 u x + α 1 * partialDeriv 1 u x)

/-- A function `u : Plane → ℝ` is `L`-harmonic on `D` if it is `C²` on `D` and solves
`L u = Δ u + α · ∇ u = 0` everywhere on `D`. -/
def IsLHarmonic (α : Plane) (D : Set Plane) (u : Plane → ℝ) : Prop :=
  ContDiffOn ℝ 2 u D ∧ ∀ x ∈ D, driftLaplacian α u x = 0

/-- A bounded simply connected Jordan domain in `ℝ²`: a nonempty bounded open connected and
simply connected set whose topological boundary is homeomorphic to the unit circle. -/
def IsBoundedJordanDomain (D : Set Plane) : Prop :=
  IsOpen D ∧
  Bornology.IsBounded D ∧
  D.Nonempty ∧
  IsPreconnected D ∧
  SimplyConnectedSpace D ∧
  Nonempty (Metric.sphere (0 : Plane) 1 ≃ₜ frontier D)

/-- A family of Borel measures `ω` on `ℝ²` indexed by `x ∈ closure D` is the `L`-elliptic
(`L`-harmonic) measure for `D` and `L u = Δ u + α · ∇ u` when:
1. each `ω x` (`x ∈ closure D`) is a probability measure supported on `∂D = frontier D`;
2. `ω x = δ_x` for every boundary point `x ∈ ∂D`;
3. for every Borel set `E ⊆ ∂D`, `x ↦ (ω x E).toReal` is `L`-harmonic in `D`;
4. for every continuous `g` on `∂D`, `x ↦ ∫ y, g y ∂(ω x)` solves the Dirichlet problem
   for `L` on `D` with boundary data `g`;
5. every classical solution `u ∈ C(closure D) ∩ C²(D)` of `L u = 0` is represented by
   `u x = ∫ y, u y ∂(ω x)` on `closure D`. -/
def IsEllipticMeasure (α : Plane) (D : Set Plane) (ω : Plane → Measure Plane) : Prop :=
  (∀ x ∈ closure D, IsProbabilityMeasure (ω x)) ∧
  (∀ x ∈ closure D, ω x (frontier D)ᶜ = 0) ∧
  (∀ x ∈ frontier D, ω x = Measure.dirac x) ∧
  (∀ E : Set Plane, MeasurableSet E → E ⊆ frontier D →
    IsLHarmonic α D (fun x => (ω x E).toReal)) ∧
  (∀ g : Plane → ℝ, ContinuousOn g (frontier D) →
    ContinuousOn (fun x => ∫ y, g y ∂(ω x)) (closure D) ∧
    IsLHarmonic α D (fun x => ∫ y, g y ∂(ω x)) ∧
    ∀ x ∈ frontier D, (∫ y, g y ∂(ω x)) = g x) ∧
  (∀ u : Plane → ℝ, ContinuousOn u (closure D) → IsLHarmonic α D u →
    ∀ x ∈ closure D, u x = ∫ y, u y ∂(ω x))

/-- A homeomorphism `f : closure D₁ ≃ₜ closure D₂` preserves the elliptic measures `ω₁, ω₂`
when it maps `D₁` onto `D₂` and satisfies `ω₁ x E = ω₂ (f x) (f '' E)` for every
`x ∈ closure D₁` and every Borel set `E ⊆ frontier D₁`. -/
def PreservesEllipticMeasure (D₁ D₂ : Set Plane)
    (ω₁ ω₂ : Plane → Measure Plane) (f : closure D₁ ≃ₜ closure D₂) : Prop :=
  (∀ x : closure D₁, (x : Plane) ∈ D₁ ↔ (f x : Plane) ∈ D₂) ∧
  ∀ (x : closure D₁) (E : Set Plane),
    MeasurableSet E → E ⊆ frontier D₁ →
    ω₁ x E = ω₂ (f x) (Subtype.val '' (f '' (Subtype.val ⁻¹' E)))

/-- For every constant drift `α ∈ ℝ²` and every pair of bounded simply connected Jordan domains
`D₁, D₂ ⊂ ℝ²` equipped with their `L`-elliptic measures `ω₁, ω₂` for `L u = Δ u + α · ∇ u`,
there exists a homeomorphism `f : closure D₁ ≃ₜ closure D₂` mapping `D₁` onto `D₂` and
preserving elliptic measure. -/
theorem main :
    ∀ (α : Plane) (D₁ D₂ : Set Plane),
      IsBoundedJordanDomain D₁ → IsBoundedJordanDomain D₂ →
      ∀ (ω₁ ω₂ : Plane → Measure Plane),
        IsEllipticMeasure α D₁ ω₁ → IsEllipticMeasure α D₂ ω₂ →
        ∃ f : closure D₁ ≃ₜ closure D₂,
          PreservesEllipticMeasure D₁ D₂ ω₁ ω₂ f := by
  sorry

end OMA.S_mo_66706
