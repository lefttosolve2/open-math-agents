import Mathlib

/-!
# mx² − 6mx + 5m + 1 > 0 for all real x iff 0 ≤ m < 1/4

The question: find the set of all values of `m` for which `mx² − 6mx + 5m + 1 > 0` for all real `x`. Answer: exactly `0 ≤ m < 1/4`.

Source: https://math.stackexchange.com/questions/3240052
-/

namespace OMA.S_mse_3240052

theorem main : ∀ m : ℝ, (∀ x : ℝ, m * x ^ 2 - 6 * m * x + 5 * m + 1 > 0) ↔ 0 ≤ m ∧ m < 1 / 4 := by
  sorry

end OMA.S_mse_3240052
