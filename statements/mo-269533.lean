import Mathlib

/-! Source: https://mathoverflow.net/questions/269533 -/

namespace OMA.S_mo_269533

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Under uniform concentration on metrizable weakly compact sets, weak convergence of probability measures also tests bounded measurable weakly sequentially continuous functions. -/
theorem main : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
  let W := WeakSpace ℝ X;
  letI : MeasurableSpace W := borel W;
  ∀ (μs : ℕ → ProbabilityMeasure W) (μ : ProbabilityMeasure W)
    [Measure.InnerRegular (μ : Measure W)],
    (∀ g : BoundedContinuousFunction W ℝ, Tendsto (fun n => ∫ x, g x ∂(μs n : Measure W)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure W)))) →
    (∀ ε : ℝ, 0 < ε → ∃ K : Set W, IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧
      ∀ n, (μs n : Measure W) Kᶜ ≤ ENNReal.ofReal ε) →
    ∀ (f : W → ℝ) (C : ℝ), Measurable f → SeqContinuous f →
      (∀ x, ‖f x‖ ≤ C) →
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure W)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure W))) := by sorry

end OMA.S_mo_269533
