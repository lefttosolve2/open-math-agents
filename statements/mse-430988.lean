import Mathlib

/-!
# x²/(1 + sin²(1/x)), with value 0 at 0, is continuous at 0

The question: prove that `f(x) = x²/(1 + sin²(1/x))` for `x ≠ 0`, `f(0) = 0`, is continuous at `0`. `f` is given by these two rules as hypotheses. `|f(x)| ≤ x²` for every `x`, and `x² → 0`.

Source: https://math.stackexchange.com/questions/430988
-/

namespace OMA.S_mse_430988

theorem main : ∀ f : ℝ → ℝ, (∀ x, x ≠ 0 → f x = x ^ 2 / (1 + Real.sin (1 / x) ^ 2)) → f 0 = 0 → ContinuousAt f 0 := by
  sorry

end OMA.S_mse_430988
