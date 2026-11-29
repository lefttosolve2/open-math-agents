import Mathlib

/-! MathOverflow question 337473: https://mathoverflow.net/questions/337473 -/

namespace OMA.S_mo_337473

open MeasureTheory Set

universe u

/-- After conditioning on a positive-probability event, the mean is
continuous on the entire closed interval. The displayed quotient is the
integral against the normalized restriction of the original measure. -/
theorem main : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Set.Icc (0 : ℝ) 1 → Ω → ℝ), (∀ t, Measurable (X t)) →
    (∀ t, Integrable (X t) μ) → (∀ᵐ ω ∂μ, Continuous (fun t => X t ω)) →
    ∃ Y : Set Ω, MeasurableSet Y ∧ μ Y ≠ 0 ∧
      Continuous (fun t => (∫ ω in Y, X t ω ∂μ) / (μ Y).toReal) := by sorry

end OMA.S_mo_337473
