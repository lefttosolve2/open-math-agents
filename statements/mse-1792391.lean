import Mathlib

/-!
# x^a / x^b → 0 as x → ∞ for 0 ≤ a < b

The question: prove `lim_{x→∞} x^a / x^b = 0` for all nonnegative constants `a < b`. Real exponents. For `x > 0`, `x^a / x^b = x^{−(b − a)}`, and `b − a > 0`.

Source: https://math.stackexchange.com/questions/1792391
-/

namespace OMA.S_mse_1792391

theorem main : ∀ a b : ℝ, 0 ≤ a → a < b → Filter.Tendsto (fun x : ℝ => x ^ a / x ^ b) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1792391
