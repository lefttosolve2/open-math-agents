import Mathlib

/-!
# If f(xy) = x f(x) + y f(y) for all reals, then f = 0

The question: prove that `f(x) = 0` for all `x ∈ ℝ` when `f(xy) = xf(x) + yf(y)` for all `x, y`. `x = y = 0` gives `f(0) = 0`; `y = 0` gives `x f(x) = f(0) = 0`, so `f(x) = 0` for `x ≠ 0`.

Source: https://math.stackexchange.com/questions/4484375
-/

namespace OMA.S_mse_4484375

theorem main : ∀ f : ℝ → ℝ, (∀ x y : ℝ, f (x * y) = x * f x + y * f y) → ∀ x : ℝ, f x = 0 := by
  sorry

end OMA.S_mse_4484375
