import Mathlib

/-!
# Lebesgue density bounded away from zero and one

Source: https://mathoverflow.net/questions/259430
-- Credit: @max-otc

Claim: there exist a metric probability space `X` and a measurable set `A` of
positive measure such that the Lebesgue density of `A` is bounded away from
`0` and `1` almost everywhere, i.e. there is `ε > 0` such that for almost every
`x`, for all sufficiently small `r > 0`,
`ε ≤ μ(A ∩ B(x,r)) / μ(B(x,r)) ≤ 1 - ε`.
-/

namespace OMA.S_mo_259430

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (A : Set X),
      MeasurableSet A ∧ μ A ≠ 0 ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ᵐ x ∂μ,
            ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              ε ≤ (μ (A ∩ Metric.ball x r)).toReal / (μ (Metric.ball x r)).toReal ∧
                (μ (A ∩ Metric.ball x r)).toReal / (μ (Metric.ball x r)).toReal ≤ 1 - ε := by
  sorry

end OMA.S_mo_259430
