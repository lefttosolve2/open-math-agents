import Mathlib

/-!
# Metric (f-divergence) on space of probability measures that satisfies pythagorean theorem

Source: https://mathoverflow.net/questions/348715
Credit: @marcusbuffett

The metric can be taken to be the Hilbert distance between vectors of
weighted integrals of a countable separating family of bounded continuous
functions. Compactness of the convex sets is with respect to weak convergence.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMA.S_mo_348715

universe u

noncomputable def mixture {E : Type u} [MeasurableSpace E]
    (a b : ℝ≥0) (hab : a + b = 1) (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(a : ℝ≥0∞) • μ.toMeasure + (b : ℝ≥0∞) • ν.toMeasure,
    ⟨by simpa [← ENNReal.coe_add] using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hab⟩⟩

def isConvex {E : Type u} [MeasurableSpace E] (Q : Set (ProbabilityMeasure E)) : Prop :=
  ∀ ⦃μ ν⦄, μ ∈ Q → ν ∈ Q → ∀ (a b : ℝ≥0) (hab : a + b = 1), mixture a b hab μ ν ∈ Q

theorem main :
    ∀ {E : Type u} [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E],
      ∃ metric : MetricSpace (ProbabilityMeasure E),
        let d := @dist (ProbabilityMeasure E) metric.toDist
        Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E => d p.1 p.2) ∧
        ∀ (Q : Set (ProbabilityMeasure E)) (θ : ProbabilityMeasure E),
          Q.Nonempty → IsCompact Q → isConvex Q →
          ∃ p ∈ Q, ∀ μ ∈ Q, d p θ ^ 2 + d μ p ^ 2 ≤ d μ θ ^ 2 := by
  sorry

end OMA.S_mo_348715
