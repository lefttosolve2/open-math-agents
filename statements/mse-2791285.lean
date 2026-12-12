import Mathlib

/-!
# f(x) = (x + √(x² + 1))/2 shrinks distances but has no fixed point

The question: let `f(x) = (x + √(x² + 1))/2` on `ℝ`; show that `|f(x) − f(y)| < |x − y|` for all `x ≠ y`, and that `f` has no fixed point. The metric is the usual one, as the question assumes. With `u = √(x² + 1)` and `v = √(y² + 1)`, `(uv)² = (1 + xy)² + (x − y)² > (1 + xy)²`, so `uv > 1 + xy` and `(u − v)² < (x − y)²`; then `|f(x) − f(y)| ≤ (|x − y| + |u − v|)/2 < |x − y|`. A fixed point would give `√(x² + 1) = x`, so `x² + 1 = x²`.

Source: https://math.stackexchange.com/questions/2791285
-/

namespace OMA.S_mse_2791285

theorem main : (∀ x y : ℝ, x ≠ y → |(x + Real.sqrt (x ^ 2 + 1)) / 2 - (y + Real.sqrt (y ^ 2 + 1)) / 2| < |x - y|) ∧ ∀ x : ℝ, (x + Real.sqrt (x ^ 2 + 1)) / 2 ≠ x := by
  sorry

end OMA.S_mse_2791285
