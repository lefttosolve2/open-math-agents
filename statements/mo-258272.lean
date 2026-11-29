import Mathlib

/-!
# Tail comparison of bounded random variables with ordered moments

Source: https://mathoverflow.net/questions/258272
Credit: @marcusbuffett

Let `X` and `Y` be positive bounded random variables with `E X = E Y` and
`E X ^ k ≥ E Y ^ k` for every integer `k > 1`. The question asks whether
there is `a₀` with `F_X(a) ≤ F_Y(a)` for every `a > a₀`, where `F_X` and
`F_Y` are the cumulative distribution functions.
-/

namespace OMA.S_mo_258272

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Ω → ℝ),
      Measurable X → Measurable Y →
      (∀ ω, 0 < X ω) → (∀ ω, 0 < Y ω) →
      (∃ C : ℝ, ∀ ω, X ω ≤ C) → (∃ C : ℝ, ∀ ω, Y ω ≤ C) →
      ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P →
      (∀ k : ℕ, 1 < k → ∫ ω, Y ω ^ k ∂P ≤ ∫ ω, X ω ^ k ∂P) →
      ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a →
        P {ω | X ω ≤ a} ≤ P {ω | Y ω ≤ a} := by
  sorry

end OMA.S_mo_258272
