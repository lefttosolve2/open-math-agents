import Mathlib

/-!
# Strict convexity and local strong convexity at a minimizer

MathOverflow 90597, the general implication considered in the question
and refuted by the quartic example in the answer.
https://mathoverflow.net/questions/90597
-/

namespace OMA.S_mo_90597

theorem main : ∀ (f : ℝ → ℝ) (x₀ : ℝ),
    StrictConvexOn ℝ Set.univ f →
    IsMinOn f Set.univ x₀ →
    ∃ r > 0, ∃ m > 0, StrongConvexOn (Metric.ball x₀ r) m f := by
  sorry

end OMA.S_mo_90597
