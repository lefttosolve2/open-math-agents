import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Holder

/-!
# How strange are Hölder domains? (MathOverflow 337084)

A planar Jordan domain `D ⊆ ℂ` is called a *Hölder domain* if there exists a Hölder continuous
Riemann map `f : 𝔻 → D` from the open unit disk `𝔻 = {z ∈ ℂ : ‖z‖ < 1}` onto `D`. Endowing `D̄`
with its intrinsic shortest-path (inner) distance `ρ` and `D` with two-dimensional Lebesgue
measure `m` (as in Gyrya–Saloff-Coste and the companion question MathOverflow 336224 cited in
Comment 1), MathOverflow 337084 asks whether there exists a Jordan domain that is a Hölder domain
and satisfies neither the volume doubling property nor the uniform Poincaré inequality.

Reference: https://mathoverflow.net/questions/337084
-/

namespace OMA.S_mo_337084

/-- The open unit disk `𝔻 = {z ∈ ℂ : ‖z‖ < 1}`. -/
def unitDisk : Set ℂ :=
  Metric.ball (0 : ℂ) 1

/-- A subset `J ⊆ ℂ` is a Jordan curve if it is the image of a topological embedding of the unit
circle into `ℂ`. -/
def IsJordanCurve (J : Set ℂ) : Prop :=
  ∃ γ : Metric.sphere (0 : ℂ) 1 → ℂ, Topology.IsEmbedding γ ∧ Set.range γ = J

/-- A subset `D ⊆ ℂ` is a planar Jordan domain if it is open, connected, bounded, and simply
connected, and its topological boundary `frontier D` is a Jordan curve. -/
def IsJordanDomain (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ SimplyConnectedSpace D ∧
    IsJordanCurve (frontier D)

/-- A map `f : ℂ → ℂ` is a Riemann map onto `D` if it maps `𝔻` biholomorphically onto `D` (with
holomorphic inverse guaranteed automatically for injective holomorphic maps on open subsets of `ℂ`)
and extends continuously and bijectively from `𝔻̄` onto `D̄` (Carathéodory extension). -/
def IsRiemannMap (f : ℂ → ℂ) (D : Set ℂ) : Prop :=
  DifferentiableOn ℂ f unitDisk ∧ Set.BijOn f unitDisk D ∧
    ContinuousOn f (closure unitDisk) ∧ Set.BijOn f (closure unitDisk) (closure D)

/-- A domain `D ⊆ ℂ` is a Hölder domain if there exists a Riemann map `f : 𝔻 → D` that is `α`-Hölder
continuous on `𝔻` for some `α > 0` and `C ≥ 0`. -/
def IsHolderDomain (D : Set ℂ) : Prop :=
  ∃ (f : ℂ → ℂ) (C α : NNReal), 0 < α ∧ IsRiemannMap f D ∧ HolderOnWith C α f unitDisk

/-- The intrinsic shortest-path distance `ρ(x, y)` on `D̄`, defined as the infimum of curve lengths
over continuous paths `γ : [0, 1] → ℂ` from `x` to `y` whose open interior `γ((0, 1))` lies in
`D`. -/
noncomputable def innerDist (D : Set ℂ) (x y : ℂ) : ENNReal :=
  ⨅ (γ : ℝ → ℂ) (_ : ContinuousOn γ (Set.Icc 0 1)) (_ : γ 0 = x) (_ : γ 1 = y)
    (_ : Set.MapsTo γ (Set.Ioo 0 1) D), eVariationOn γ (Set.Icc 0 1)

/-- The open intrinsic ball `{y ∈ D : ρ(x, y) < r}` in `D` centered at `x` of radius `r`. -/
def innerBall (D : Set ℂ) (x : ℂ) (r : ℝ) : Set ℂ :=
  {y ∈ D | innerDist D x y < ENNReal.ofReal r}

/-- Volume doubling property for Lebesgue measure on `D` with respect to the intrinsic metric on
`D̄`: there exists `C > 0` such that `m(B(x, 2r)) ≤ C m(B(x, r))` for all `x ∈ D̄` and `r > 0`. -/
def HasVolumeDoubling (D : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ closure D, ∀ r : ℝ, 0 < r →
      MeasureTheory.volume (innerBall D x (2 * r)) ≤
        ENNReal.ofReal C * MeasureTheory.volume (innerBall D x r)

/-- Uniform `L²` Poincaré inequality on `(D̄, ρ, m)` (MathOverflow 336224, `(*)`): there exists
`P₀ > 0` such that `inf_{ξ ∈ ℝ} ∫_{B(x, r)} |u - ξ|² dm ≤ P₀ r² ∫_{B(x, r)} |∇u|² dm` for all
`x ∈ D̄`, `r > 0`, and smooth `u` on `D` with square-integrable value and gradient on `B(x, r)`. -/
def HasUniformPoincare (D : Set ℂ) : Prop :=
  ∃ P₀ : ℝ, 0 < P₀ ∧
    ∀ x ∈ closure D, ∀ r : ℝ, 0 < r →
      ∀ u : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u D →
        MeasureTheory.IntegrableOn (fun y => (u y) ^ 2) (innerBall D x r) →
        MeasureTheory.IntegrableOn (fun y => ‖fderiv ℝ u y‖ ^ 2) (innerBall D x r) →
          (⨅ ξ : ℝ, ∫ y in innerBall D x r, (u y - ξ) ^ 2) ≤
            P₀ * r ^ 2 * ∫ y in innerBall D x r, ‖fderiv ℝ u y‖ ^ 2

/-- There exists a planar Jordan domain that is a Hölder domain and possesses neither the volume
doubling property nor the uniform Poincaré inequality (MathOverflow 337084). -/
theorem main :
    ∃ D : Set ℂ,
      IsJordanDomain D ∧
        IsHolderDomain D ∧
        ¬ HasVolumeDoubling D ∧
        ¬ HasUniformPoincare D := by
  sorry

end OMA.S_mo_337084
