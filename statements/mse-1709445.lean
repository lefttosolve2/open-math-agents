import Mathlib

/-!
# f(x) = x/(1 + x) satisfies f(x + y) < f(x) + f(y) for x, y > 0

The question: for `f(x) = x/(1 + x)`, show without calculus that `x, y > 0` implies `f(x + y) < f(x) + f(y)`. Clearing the positive denominators, with `s = x + y`, the right side minus the left side is `2xy + xy·s > 0`.

Source: https://math.stackexchange.com/questions/1709445
-/

namespace OMA.S_mse_1709445

theorem main : ∀ x y : ℝ, 0 < x → 0 < y → (x + y) / (1 + (x + y)) < x / (1 + x) + y / (1 + y) := by
  sorry

end OMA.S_mse_1709445
