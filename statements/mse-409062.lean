import Mathlib

/-!
# All f with f(1-x) = f(x) + 1 - 2x

The question asks to find all functions `f` with `f(1-x) = f(x) + 1 - 2x`.
Formalized here for `f : ℝ → ℝ`: the solutions are exactly `f(x) = x + g(x)` with `g(1-x) = g(x)` for all `x`.

Source: https://math.stackexchange.com/questions/409062
-/

namespace OMA.S_mse_409062

theorem main : ∀ f : ℝ → ℝ, (∀ x, f (1 - x) = f x + 1 - 2 * x) ↔ ∃ g : ℝ → ℝ, (∀ x, g (1 - x) = g x) ∧ ∀ x, f x = x + g x := by
  sorry

end OMA.S_mse_409062
