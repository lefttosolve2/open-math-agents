import Mathlib

/-!
# If f(0) = g(0) and f′ < g′ everywhere then f(x) < g(x) for x > 0

The question asks: let `f`, `g : ℝ → ℝ` be differentiable with `f(0) = g(0)` and `f′(x) < g′(x)` for all real `x`; prove that `f(x) < g(x)` for all `x > 0`.

Source: https://math.stackexchange.com/questions/586118
-/

namespace OMA.S_mse_586118

theorem main : ∀ f g : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ g → f 0 = g 0 → (∀ x, deriv f x < deriv g x) → ∀ x > 0, f x < g x := by
  sorry

end OMA.S_mse_586118
