import Mathlib

/-!
# If |f(x)| ≤ x² for all x, then f is differentiable at 0 with f′(0) = 0

The question: if `f : ℝ → ℝ` satisfies `|f(x)| ≤ x²` for all `x`, prove `f` is differentiable at `0`. Stated with the value `f′(0) = 0`. `f(0) = 0`, and the difference quotient satisfies `|f(x)/x| ≤ |x| → 0`.

Source: https://math.stackexchange.com/questions/2437313
-/

namespace OMA.S_mse_2437313

theorem main : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ x ^ 2) → HasDerivAt f 0 0 := by
  sorry

end OMA.S_mse_2437313
