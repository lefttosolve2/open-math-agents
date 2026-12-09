import Mathlib

/-!
# f(0) = 0 and f′ > f everywhere ⟹ f(x) > 0 for x > 0

The question: if `f` is a `C¹` function with `f(0) = 0` and `f′(x) > f(x)` for all `x ∈ ℝ`, then `f(x) > 0` for all `x > 0`. Formalized for differentiable `f` (the proof does not need continuity of `f′`). The proof shows `e^{−x} f(x)` is strictly increasing.

Source: https://math.stackexchange.com/questions/248076
-/

namespace OMA.S_mse_248076

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → f 0 = 0 → (∀ x, deriv f x > f x) → ∀ x : ℝ, 0 < x → 0 < f x := by
  sorry

end OMA.S_mse_248076
