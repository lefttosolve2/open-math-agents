import Mathlib

/-!
# f(x+1) = f(x) + 2x + 1 forces f(x) - x^2 to be 1-periodic

The question asks for all `f` with `f(x+1) = f(x) + 2x + 1`; the solutions are `x^2` plus a function of period `1`.
Formalized here: from the functional equation, `f(x+1) - (x+1)^2 = f(x) - x^2` for every real `x`.

Source: https://math.stackexchange.com/questions/4810284
-/

namespace OMA.S_mse_4810284

theorem main : ∀ f : ℝ → ℝ, (∀ x, f (x + 1) = f x + 2 * x + 1) → ∀ x, f (x + 1) - (x + 1) ^ 2 = f x - x ^ 2 := by
  sorry

end OMA.S_mse_4810284
