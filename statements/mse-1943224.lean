import Mathlib

/-!
# If f(x+h) − f(x) = h f′(x) for all x and h, then f is affine

The question: `f` is differentiable and `f(x + h) − f(x) = h f′(x)` for every `x` and `h`; prove `f(x) = kx + n` for constants `k, n`. Taking `x = 0` gives `f(h) = f′(0)·h + f(0)`.

Source: https://math.stackexchange.com/questions/1943224
-/

namespace OMA.S_mse_1943224

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → (∀ x h, f (x + h) - f x = h * deriv f x) → ∃ k c : ℝ, ∀ x, f x = k * x + c := by
  sorry

end OMA.S_mse_1943224
