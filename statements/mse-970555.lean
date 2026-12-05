import Mathlib

/-!
# If f(x)g(x) = 1, then f'/f + g'/g = 0

The question: if `f` and `g` are differentiable and `f(x)g(x) = 1` for all `x`, show that `f'(x)/f(x) + g'(x)/g(x) = 0`. Stated for `f, g : ℝ → ℝ`. Differentiating the product gives `f'g + fg' = 0`, and `f, g` never vanish, so `f'/f + g'/g = (f'g + fg')/(fg) = 0`.

Source: https://math.stackexchange.com/questions/970555
-/

namespace OMA.S_mse_970555

theorem main : ∀ f g : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ g → (∀ x, f x * g x = 1) → ∀ x, deriv f x / f x + deriv g x / g x = 0 := by
  sorry

end OMA.S_mse_970555
