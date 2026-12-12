import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A one-datum test for a Dirac limit of harmonic measures

Source: https://mathoverflow.net/questions/344880
Credit: @thatoneguy006

Take the compact metric space below to be the boundary of the bounded
domain, and apply the statement to the harmonic measures along the
given sequence or along any subsequence. The probability measures
converge weakly to the point mass at the proposed boundary point
exactly when the harmonic extension of distance to that point tends
to zero. The same boundary datum gives the exact worst-case error
over the one-Lipschitz test functions at each point of the sequence.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_344880

noncomputable def pointMass {S : Type*} [MeasurableSpace S] (y : S) :
    ProbabilityMeasure S :=
  ⟨Measure.dirac y, Measure.dirac.isProbabilityMeasure⟩

noncomputable def meanDistance {S : Type*} [MetricSpace S] [MeasurableSpace S]
    (y : S) (μ : ProbabilityMeasure S) : ℝ :=
  ∫ x, dist x y ∂(μ : Measure S)

theorem main :
    ∀ {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S]
    [BorelSpace S] (y : S) (ω : ℕ → ProbabilityMeasure S),
    (∀ μ : ProbabilityMeasure S,
      IsGreatest {r : ℝ | ∃ f : S → ℝ, LipschitzWith 1 f ∧
        r = |(∫ x, f x ∂(μ : Measure S)) - f y|} (meanDistance y μ)) ∧
    (Tendsto ω atTop (𝓝 (pointMass y)) ↔
      Tendsto (fun n => meanDistance y (ω n)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_344880

