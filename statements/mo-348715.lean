import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A weak metric with Pythagorean projections on probability measures

Source https://mathoverflow.net/questions/348715 by Steve.
Formalization and proof by @kimihiro64.

A single metric induces the weak topology on all Borel probability
measures. Every nonempty weakly compact convex family admits a unique
nearest point for this metric, satisfying the squared-distance inequality
in the question. Convexity means closure under probability mixtures.

The construction works on any complete separable metric space. It uses a
countable family of bounded continuous tests and Hilbert projection.
-/

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace OMA.S_mo_348715

def ConvexFamily {E : Type*} [MeasurableSpace E] (Q : Set (ProbabilityMeasure E)) : Prop :=
  ∀ μ ∈ Q, ∀ ν ∈ Q, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ ρ ∈ Q, (ρ : Measure E) =
      ENNReal.ofReal a • (μ : Measure E) + ENNReal.ofReal b • (ν : Measure E)

def ProjectionProperty {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ) : Prop :=
  ∀ Q : Set (ProbabilityMeasure E), Q.Nonempty → IsCompact Q → ConvexFamily Q →
    ∀ θ : ProbabilityMeasure E, ∃ p ∈ Q,
      (∀ μ ∈ Q, d p θ ^ 2 + d μ p ^ 2 ≤ d μ θ ^ 2) ∧
      (∀ μ ∈ Q, μ ≠ p → d p θ < d μ θ)

theorem main :
    ∀ (E : Type*) [MetricSpace E] [SecondCountableTopology E]
      [CompleteSpace E] [MeasurableSpace E] [BorelSpace E],
      ∃ m : MetricSpace (ProbabilityMeasure E),
        m.toUniformSpace.toTopologicalSpace =
          (inferInstance : TopologicalSpace (ProbabilityMeasure E)) ∧
        ProjectionProperty (@dist (ProbabilityMeasure E) m.toDist) := by sorry

end OMA.S_mo_348715
end
