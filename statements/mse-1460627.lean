import Mathlib

/-!
# f = 0 on ℚ and x² off ℚ has lim_{x→0} f(x) = 0

The question: for `f(x) = 0` if `x` is rational and `f(x) = x²` if `x` is irrational, prove `lim_{x→0} f(x) = 0`. Stated for any `f : ℝ → ℝ` satisfying those two rules. `0 ≤ f(x) ≤ x²` everywhere, and `x² → 0`; squeeze.

Source: https://math.stackexchange.com/questions/1460627
-/

namespace OMA.S_mse_1460627

theorem main : ∀ f : ℝ → ℝ, (∀ x : ℝ, (∃ q : ℚ, (q : ℝ) = x) → f x = 0) → (∀ x : ℝ, Irrational x → f x = x ^ 2) → Filter.Tendsto f (nhds 0) (nhds 0) := by
  sorry

end OMA.S_mse_1460627
