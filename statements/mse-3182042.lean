import Mathlib

/-!
# f(x - y) = f(x) + f(y) - 2xy forces f(x) = x²

The question asks for all functions `f` with `f(x − y) = f(x) + f(y) − 2xy` for all real `x, y`.
Formalized here: any such `f : ℝ → ℝ` satisfies `f x = x ^ 2`.

Source: https://math.stackexchange.com/questions/3182042
-/

namespace OMA.S_mse_3182042

theorem main : ∀ f : ℝ → ℝ, (∀ x y : ℝ, f (x - y) = f x + f y - 2 * x * y) → ∀ x, f x = x ^ 2 := by
  sorry

end OMA.S_mse_3182042
