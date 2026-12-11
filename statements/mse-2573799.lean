import Mathlib

/-!
# If f' = g, g' = −f and f(0) = g(0) = 0, then f = g = 0

The question: `f, g : ℝ → ℝ` are differentiable with `f' = g`, `g' = −f` and `f(0) = g(0) = 0`; show `f(x) = g(x) = 0` for all `x`. The function `h = f² + g²` has `h' = 2fg − 2gf = 0`, so `h` is constant, equal to `h(0) = 0`.

Source: https://math.stackexchange.com/questions/2573799
-/

namespace OMA.S_mse_2573799

theorem main : ∀ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) → (∀ x, HasDerivAt g (-f x) x) → f 0 = 0 → g 0 = 0 → ∀ x, f x = 0 ∧ g x = 0 := by
  sorry

end OMA.S_mse_2573799
