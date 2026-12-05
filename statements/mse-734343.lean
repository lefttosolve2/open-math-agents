import Mathlib

/-!
# |(a + b)/(1 + a b̄)| < 1 for complex |a| < 1, |b| < 1

The question: for complex `a, b` with `|a| < 1` and `|b| < 1`, show `|(a + b)/(1 + a b̄)| < 1`.

Source: https://math.stackexchange.com/questions/734343
-/

namespace OMA.S_mse_734343

theorem main : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ‖(a + b) / (1 + a * (starRingEnd ℂ) b)‖ < 1 := by
  sorry

end OMA.S_mse_734343
