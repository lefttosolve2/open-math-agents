import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Uniform isoperimetric constant from volume bounds, L² Sobolev, and L² Poincaré

Source: https://mathoverflow.net/questions/75812

Suppose `(X^m, g)` is a closed smooth Riemannian manifold of dimension `m` (`m ≥ 3`) satisfying:
1. `κ r^m ≤ Vol(B(x, r)) ≤ κ⁻¹ r^m` for every `x ∈ X` and every `r ∈ (0, 1)`;
2. `(∫_X |f|^{2m/(m-2)})^{(m-2)/m} ≤ C_S (∫_X (|f|² + |∇f|²))` for every `C¹` function `f`;
3. `∫_X |f|² ≤ C_P (∫_X |∇f|² + (∫_X f)²)` for every `C¹` function `f`.

Does there exist a constant `I > 0` depending only on `m, κ, C_S, C_P` such that
`Area(∂Ω)^m / Vol(Ω)^{m-1} ≥ I` for every smooth domain `Ω ⊆ X` satisfying
`Vol(Ω) ≤ (1/2) Vol(X)`?

Formalization notes:
* The critical `L²` Sobolev exponent `2m / (m - 2)` requires `m ≥ 3`.
* A closed smooth Riemannian `m`-manifold is formalized using Mathlib's native
  `IsManifold (𝓡 m) ∞ X`, `RiemannianBundle`, `IsContMDiffRiemannianBundle`, and
  `IsRiemannianManifold (𝓡 m) X` (with `CompactSpace X`, `ConnectedSpace X`,
  `SecondCountableTopology X`, and geodesic extended distance `edist = riemannianEDist (𝓡 m)`).
* `riemannianMeasure d` is the `d`-dimensional Hausdorff measure normalized by the Euclidean
  Haar scalar factor so that it coincides with Lebesgue measure on `EuclideanSpace ℝ (Fin d)`,
  hence equals the canonical Riemannian `m`-volume for `d = m` and `(m - 1)`-dimensional boundary
  area for `d = m - 1`.
* `gradNorm m f x` is the dual operator norm of `mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f x` with respect to the
  Riemannian norm on `TangentSpace (𝓡 m) x`, which equals `|∇_g f(x)|` by Riesz representation.
* `IsSmoothDomain m Ω` states that `Ω` is a connected (in particular nonempty) open set whose
  topological boundary `frontier Ω` is locally the regular zero level set of a smooth function
  with `Ω` on the strict sublevel side.
-/

namespace OMA.S_mo_75812

open Bundle Manifold MeasureTheory
open scoped Bundle ContDiff Manifold

/-- Standard `m`-dimensional Euclidean model space. -/
abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The `d`-dimensional Riemannian measure on an extended metric space `X`, obtained by
normalizing `d`-dimensional Hausdorff measure so that it agrees with Lebesgue measure on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def riemannianMeasure (d : ℕ) {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  ENNReal.ofReal
    (Measure.addHaarScalarFactor
      (volume : Measure (Model d))
      (Measure.hausdorffMeasure (d : ℝ) : Measure (Model d))) •
    Measure.hausdorffMeasure (d : ℝ)

/-- Pointwise Riemannian gradient norm `|∇f(x)|` of `f : X → ℝ`, defined as the dual norm of
`mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f x` on `TangentSpace (𝓡 m) x`. -/
noncomputable def gradNorm (m : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model m) X] [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 m) x)]
    (f : X → ℝ) (x : X) : ℝ :=
  sSup {t : ℝ | ∃ v : TangentSpace (𝓡 m) x, ‖v‖ ≤ 1 ∧ t = |show ℝ from mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f x v|}

/-- A smooth domain `Ω` in a smooth `m`-manifold `X`: a connected open set whose boundary is
locally a smooth regular hypersurface separating `Ω` from its exterior. -/
def IsSmoothDomain (m : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Model m) X]
    (Ω : Set X) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
    ∀ p ∈ frontier Ω, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
      ∃ φ : X → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ φ ∧
        mfderiv (𝓡 m) 𝓘(ℝ, ℝ) φ p ≠ 0 ∧
        Ω ∩ U = {x ∈ U | φ x < 0} ∧
        frontier Ω ∩ U = {x ∈ U | φ x = 0}

/-- Uniform isoperimetric lower bound from local Euclidean volume growth, `L²` Sobolev, and
`L²` Poincaré inequalities on closed smooth Riemannian `m`-manifolds (`m ≥ 3`). -/
theorem main :
    ∀ m : ℕ, 3 ≤ m →
      ∀ κ C_S C_P : ℝ, 0 < κ → 0 < C_S → 0 < C_P →
        ∃ I : ℝ, 0 < I ∧
          ∀ (X : Type) [EMetricSpace X] [SecondCountableTopology X]
            [CompactSpace X] [ConnectedSpace X]
            [ChartedSpace (Model m) X] [IsManifold (𝓡 m) ∞ X]
            [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 m) x)]
            [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Model m) (fun x : X ↦ TangentSpace (𝓡 m) x)]
            [IsRiemannianManifold (𝓡 m) X]
            [MeasurableSpace X] [BorelSpace X],
            (∀ (x : X) (r : ℝ), 0 < r → r < 1 →
              κ * r ^ m ≤
                (riemannianMeasure m (Metric.eball x (ENNReal.ofReal r))).toReal ∧
              (riemannianMeasure m (Metric.eball x (ENNReal.ofReal r))).toReal ≤
                κ⁻¹ * r ^ m) →
            (∀ f : X → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 f →
              (∫ x, |f x| ^ ((2 * (m : ℝ)) / ((m : ℝ) - 2)) ∂riemannianMeasure m) ^
                  (((m : ℝ) - 2) / (m : ℝ)) ≤
                C_S * ∫ x, (|f x| ^ 2 + gradNorm m f x ^ 2) ∂riemannianMeasure m) →
            (∀ f : X → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) 1 f →
              (∫ x, |f x| ^ 2 ∂riemannianMeasure m) ≤
                C_P * ((∫ x, gradNorm m f x ^ 2 ∂riemannianMeasure m) +
                  (∫ x, f x ∂riemannianMeasure m) ^ 2)) →
            ∀ Ω : Set X, IsSmoothDomain m Ω →
              (riemannianMeasure m Ω).toReal ≤
                (1 / 2 : ℝ) * (riemannianMeasure m (Set.univ : Set X)).toReal →
              I ≤ (riemannianMeasure (m - 1) (frontier Ω)).toReal ^ m /
                (riemannianMeasure m Ω).toReal ^ (m - 1) := by
  sorry

end OMA.S_mo_75812
