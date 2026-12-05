import Mathlib

namespace OMA.S_mo_186602

open MeasureTheory Filter Set
open scoped Topology ENNReal

/--
https://mathoverflow.net/questions/186602

Does a continuously differentiable map with everywhere nonvanishing Jacobian
preserve upper spherical Hausdorff density almost everywhere on a set of
positive finite Hausdorff measure? A finite-dimensional real inner product
space represents Euclidean n-space in arbitrary orthonormal coordinates.
We use open metric balls, positive radii tending to zero, and the Hausdorff
measure with diameter normalization. Measurability is for the completed
Hausdorff measure. The assertion already fails for an invertible linear map
of the plane and a compact self-similar set of dimension one quarter.
There is no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/
noncomputable def density {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] (s : ℝ) (E : Set V) (x : V) : ℝ≥0∞ :=
  limsup (fun r : ℝ => μH[s] (E ∩ Metric.ball x r) / ENNReal.ofReal ((2*r)^s)) (𝓝[>] 0)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (s : ℝ) (E : Set V) (f : V → V), 0 ≤ s → NullMeasurableSet E μH[s] →
    0 < μH[s] E → μH[s] E < ⊤ → ContDiff ℝ 1 f →
    (∀ x, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) →
    ∀ᵐ x ∂(μH[s].restrict E), density s E x = density s (f '' E) (f x) := by
  sorry

end OMA.S_mo_186602

