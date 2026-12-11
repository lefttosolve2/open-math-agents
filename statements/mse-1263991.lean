import Mathlib

/-!
# If f′(x) ≠ 1 everywhere, then f(x) = x has at most one solution

The question: prove that `f(x) = x` has at most one solution if `f′(x) ≠ 1`. Stated for `f : ℝ → ℝ` differentiable everywhere with `f′(x) ≠ 1` for all `x`. If `f(u) = u` and `f(v) = v` with `u < v`, the mean value theorem gives `c` with `f′(c) = (f(v) − f(u))/(v − u) = 1`.

Source: https://math.stackexchange.com/questions/1263991
-/

namespace OMA.S_mse_1263991

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x, deriv f x ≠ 1) → ∀ a b : ℝ, f a = a → f b = b → a = b := by
  sorry

end OMA.S_mse_1263991
