import Mathlib

/-!
# If f' = λf on ℝ, then f(x) = f(0)e^{λx}

The question: if `f : ℝ → ℝ` is differentiable and `f'(x) = λ f(x)` for a real `λ`, then `f(x) = f(0) e^{λx}`. The function `g(x) = f(x) e^{−λx}` has `g' = 0`, so `g` is constant, equal to `g(0) = f(0)`.

Source: https://math.stackexchange.com/questions/2264329
-/

namespace OMA.S_mse_2264329

theorem main : ∀ f : ℝ → ℝ, ∀ l : ℝ, Differentiable ℝ f → (∀ x, deriv f x = l * f x) → ∀ x, f x = f 0 * Real.exp (l * x) := by
  sorry

end OMA.S_mse_2264329
