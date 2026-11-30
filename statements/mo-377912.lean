import Mathlib

/-!
# Signed Radon–Nikodym representation on compactly supported test functions

https://mathoverflow.net/questions/377912

A sufficient condition for the requested representation is that the reference
measure is sigma finite and the total variation of the signed measure is
absolutely continuous with respect to it. The signed integral is written as
the difference of the integrals against the two Jordan parts.
-/

open MeasureTheory

namespace OMA.S_mo_377912

theorem main :
    ∀ {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) (ν : SignedMeasure E)
      [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]
      [Measure.InnerRegular ν.totalVariation] [SigmaFinite μ],
      ν.totalVariation ≪ μ →
      ∃ f : E → ℝ, LocallyIntegrable f μ ∧
        ∀ g : C(E, ℝ), HasCompactSupport g →
          (∫ x, g x ∂ν.toJordanDecomposition.posPart) -
            (∫ x, g x ∂ν.toJordanDecomposition.negPart) =
            ∫ x, f x * g x ∂μ := by
  sorry

end OMA.S_mo_377912
