import Mathlib

/-!
# For f(x) = x³/3 − x²/2 + x + 1/12, ∫_{1/7}^{6/7} f(f(x)) dx = 5/14

The question: for `f(x) = x³/3 − x²/2 + x + 1/12`, find `∫_{1/7}^{6/7} f(f(x)) dx` without expanding `f(f(x))`. Stated: the integral is `5/14`. Since `f(1 − x) = 1 − f(x)`, also `f(f(1 − x)) = 1 − f(f(x))`, and the substitution `x ↦ 1 − x` maps `[1/7, 6/7]` to itself, so twice the integral is `∫_{1/7}^{6/7} 1 dx = 5/7`.

Source: https://math.stackexchange.com/questions/4168939
-/

namespace OMA.S_mse_4168939

theorem main : ∀ f : ℝ → ℝ, (∀ x, f x = x ^ 3 / 3 - x ^ 2 / 2 + x + 1 / 12) → ∫ x in (1 / 7 : ℝ)..(6 / 7), f (f x) = 5 / 14 := by
  sorry

end OMA.S_mse_4168939
