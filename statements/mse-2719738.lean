import Mathlib

/-!
# If f' = g and g' = f, then f² − g² is constant

The question: suppose `f` and `g` are differentiable on `ℝ` with `f(x) = g'(x)` and `g(x) = f'(x)`; show that `f² − g² = C` for some real constant `C`. The derivative of `f² − g²` is `2ff' − 2gg' = 2fg − 2gf = 0`.

Source: https://math.stackexchange.com/questions/2719738
-/

namespace OMA.S_mse_2719738

theorem main : ∀ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) → (∀ x, HasDerivAt g (f x) x) → ∃ C : ℝ, ∀ x, f x ^ 2 - g x ^ 2 = C := by
  sorry

end OMA.S_mse_2719738
