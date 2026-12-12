import Mathlib

/-!
# A continuous f : ℝ → ℝ with f(2x) = f(3x) for all x is constant

The question: show that if `f : ℝ → ℝ` is continuous and `f(2x) = f(3x)` for all `x`, then `f` is constant. Stated as `f x = f 0` for all `x`. Putting `x/3` gives `f(x) = f((2/3)x)`, so `f(x) = f((2/3)ⁿx) → f(0)` by continuity.

Source: https://math.stackexchange.com/questions/775310
-/

namespace OMA.S_mse_775310

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (2 * x) = f (3 * x)) → ∀ x, f x = f 0 := by
  sorry

end OMA.S_mse_775310
