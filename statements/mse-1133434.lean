import Mathlib

/-!
# A continuous function ℝ → ℚ is constant

The question: prove that a continuous `f : ℝ → ℚ` is constant. Stated as a continuous `f : ℝ → ℝ` taking only rational values. If `f(a) ≠ f(b)`, an irrational number lies strictly between them, and by the intermediate value theorem `f` takes that value.

Source: https://math.stackexchange.com/questions/1133434
-/

namespace OMA.S_mse_1133434

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x, ∃ q : ℚ, f x = q) → ∀ a b, f a = f b := by
  sorry

end OMA.S_mse_1133434
