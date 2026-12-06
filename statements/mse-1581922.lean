import Mathlib

/-!
# If f(xy) = f(x)f(y), f is continuous at 1 and f(1) ≠ 0, then f is continuous at every x ≠ 0

The question: `f(xy) = f(x)f(y)` for all real `x, y`, `f` is continuous at `x = 1`, and `f(1) ≠ 0`; show `f` is continuous at every `x ≠ 0`. `f(1) = f(1)²` gives `f(1) = 1`; near `x₀ ≠ 0`, `f(x) = f(x₀)·f(x/x₀)`, and `x ↦ f(x/x₀)` is continuous at `x₀` because `x₀/x₀ = 1`.

Source: https://math.stackexchange.com/questions/1581922
-/

namespace OMA.S_mse_1581922

theorem main : ∀ f : ℝ → ℝ, (∀ x y, f (x * y) = f x * f y) → ContinuousAt f 1 → f 1 ≠ 0 → ∀ x, x ≠ 0 → ContinuousAt f x := by
  sorry

end OMA.S_mse_1581922
