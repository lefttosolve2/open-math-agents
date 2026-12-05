import Mathlib
/-! # General Radon-type inverse problem
Source: https://mathoverflow.net/questions/188358
A sufficient geometric condition: arbitrarily small measured fibers of positive finite
surface mass near every point. This guarantees injectivity on continuous densities.
-/
namespace OMA.S_mo_188358
open MeasureTheory Metric
 theorem main : ∀ (n : ℕ), 0 < n →
    ∀ (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ t, 0 ≤ t → Continuous (F t)) →
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ ε : ℝ, 0 < ε →
      ∃ t z : ℝ, 0 ≤ t ∧
        (F t ⁻¹' {z}) ⊆ ball x ε ∧
        0 < Measure.hausdorffMeasure (n - 1 : ℝ) (F t ⁻¹' {z}) ∧
        Measure.hausdorffMeasure (n - 1 : ℝ) (F t ⁻¹' {z}) < ⊤) →
    ∀ f g : EuclideanSpace ℝ (Fin n) → ℝ,
    Continuous f → Continuous g →
    (∀ t z, 0 ≤ t → IntegrableOn f (F t ⁻¹' {z}) (Measure.hausdorffMeasure (n - 1 : ℝ))) →
    (∀ t z, 0 ≤ t → IntegrableOn g (F t ⁻¹' {z}) (Measure.hausdorffMeasure (n - 1 : ℝ))) →
    (∀ t z, 0 ≤ t →
      (∫ x in F t ⁻¹' {z}, f x ∂Measure.hausdorffMeasure (n - 1 : ℝ)) =
      ∫ x in F t ⁻¹' {z}, g x ∂Measure.hausdorffMeasure (n - 1 : ℝ)) → f = g := by
  sorry
end OMA.S_mo_188358
