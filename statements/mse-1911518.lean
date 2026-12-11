import Mathlib

/-!
# If f(x+y) + f(x−y) = 2f(x) and f′(0) = 1, then f′(x) = 1 everywhere

The question: `f` is differentiable on `ℝ`, `f′(0) = 1` and `f(x + y) + f(x − y) = 2f(x)` for all `x, y`; prove `f′(x) = 1` for all `x`. Applying the equation at the midpoint `t/2` twice gives `f(t) + f(0) = 2f(t/2) = f(t − x) + f(x)`, so `f(t) = f(t − x) + f(x) − f(0)`; differentiating at `t = x` gives `f′(x) = f′(0) = 1`.

Source: https://math.stackexchange.com/questions/1911518
-/

namespace OMA.S_mse_1911518

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → deriv f 0 = 1 → (∀ x y, f (x + y) + f (x - y) = 2 * f x) → ∀ x, deriv f x = 1 := by
  sorry

end OMA.S_mse_1911518
