import Mathlib

namespace OMA.S_mo_314102
open MeasureTheory

/-- Title: When the Gaussian distance integral becomes constant on a manifold?
Source: https://mathoverflow.net/questions/314102

A layer-cake characterization in terms of ball volumes, valid in particular
for the geodesic metric and volume of a closed Riemannian manifold.
The parameter s is the height of a Gaussian superlevel set. Thus its radius
is sqrt (-t log s); heights above one contribute empty balls.
Center-independent ball volumes suffice, without any isometry assumption.
-/
theorem main :
  ∀ {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (t : ℝ), 0 < t →
  (∀ x : M, (∫ y, Real.exp (-(dist x y ^ 2) / t) ∂μ) =
    (∫⁻ s : ℝ in Set.Ioi 0, μ (Metric.ball x (Real.sqrt (-t * Real.log s)))).toReal) ∧
  ((∃ c : ℝ, ∀ x : M, (∫ y, Real.exp (-(dist x y ^ 2) / t) ∂μ) = c) ↔
    (∃ c : ℝ, ∀ x : M,
      (∫⁻ s : ℝ in Set.Ioi 0, μ (Metric.ball x (Real.sqrt (-t * Real.log s)))).toReal = c)) ∧
  ((∀ (x z : M) (r : ℝ), μ (Metric.ball x r) = μ (Metric.ball z r)) →
    ∀ x z : M, (∫ y, Real.exp (-(dist x y ^ 2) / t) ∂μ) =
      (∫ y, Real.exp (-(dist z y ^ 2) / t) ∂μ)) := by sorry

end OMA.S_mo_314102
