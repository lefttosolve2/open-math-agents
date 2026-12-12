import Mathlib

/-!
# All f with f(x f(y)) = x y

The question asks to find all functions `f : ℝ → ℝ` such that `f(x·f(y)) = x·y` for all real `x, y`.
Formalized here as: the equation holds for all `x, y` exactly when `f` is the identity or `f(x) = -x`.

Source: https://math.stackexchange.com/questions/1988842
-/

namespace OMA.S_mse_1988842

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x * f y) = x * y) ↔ ((∀ x, f x = x) ∨ (∀ x, f x = -x)) := by
  sorry

end OMA.S_mse_1988842
