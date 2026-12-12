import Mathlib

/-!
# If x is irrational, so is (x + 1)/(x − 1)

The question: prove that if `x` is irrational, then `(x + 1)/(x − 1)` is irrational too. If `(x + 1)/(x − 1) = q ∈ ℚ`, then `q ≠ 1` and `x = (q + 1)/(q − 1)` would be rational.

Source: https://math.stackexchange.com/questions/2964402
-/

namespace OMA.S_mse_2964402

theorem main : ∀ x : ℝ, Irrational x → Irrational ((x + 1) / (x - 1)) := by
  sorry

end OMA.S_mse_2964402
