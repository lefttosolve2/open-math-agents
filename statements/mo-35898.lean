import Mathlib
/-! # Random, Linear, Homogeneous Difference Equations and Time Integration Methods for ODEs
https://mathoverflow.net/questions/35898
-/
namespace OMA.S_mo_35898
open MeasureTheory
/-- Summable probabilities of expansive coefficient rows suffice for pathwise boundedness. -/
theorem main : ∀ {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) (_ : 0 < k)
    (a : ℕ → Ω → A) (_ : ∀ n, Measurable (a n))
    (C : ℕ → Fin k → A → ℂ) (_ : ∀ n i, Measurable (C n i)),
    (∑' n : ℕ, μ {ω | 1 < ∑ i, ‖C n i (a n ω)‖}) ≠ ⊤ →
    ∀ᵐ ω ∂μ, ∀ y : ℕ → ℂ,
      (∀ n, y (n+k) + (∑ i : Fin k, C n i (a n ω) * y (n+i.val)) = 0) →
      ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B := by sorry
end OMA.S_mo_35898
