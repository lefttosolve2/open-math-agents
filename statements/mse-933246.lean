import Mathlib

/-!
# If f(x + y) = f(x)f(y) and f is continuous at 0, then f is continuous

The question: if `f : ℝ → ℝ` satisfies `f(x + y) = f(x)f(y)` and is continuous at `0`, prove that `f` is continuous everywhere. Near any `x`, `f(y) = f(x)·f(y − x)`, and `y ↦ f(y − x)` is continuous at `x` because `f` is continuous at `0`.

Source: https://math.stackexchange.com/questions/933246
-/

namespace OMA.S_mse_933246

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) → ContinuousAt f 0 → Continuous f := by
  sorry

end OMA.S_mse_933246
