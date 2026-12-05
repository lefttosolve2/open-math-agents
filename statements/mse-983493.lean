import Mathlib

/-!
# An additive function on ℝ is continuous at 0 iff it is continuous

The question: for `f : ℝ → ℝ` with `f(x + y) = f(x) + f(y)`, show that `f` is continuous at `0` if and only if it is continuous on `ℝ`. Near any `x`, `f(y) = f(x) + f(y − x)`, and `y ↦ f(y − x)` is continuous at `x` when `f` is continuous at `0`; the converse is immediate.

Source: https://math.stackexchange.com/questions/983493
-/

namespace OMA.S_mse_983493

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → (ContinuousAt f 0 ↔ Continuous f) := by
  sorry

end OMA.S_mse_983493
