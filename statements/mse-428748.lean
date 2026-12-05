import Mathlib

/-!
# If sin x, sin y, sin z are in arithmetic progression, cos x, cos y, cos z are not a strictly decreasing one

The question: let `x, y, z ∈ ℝ` with `sin y − sin x = sin z − sin y ≥ 0`. Show that `cos x, cos y, cos z` do not form a strictly decreasing arithmetic progression. If they did, then `sin x + sin z = 2 sin y` and `cos x + cos z = 2 cos y`, so `(sin x − sin z)² + (cos x − cos z)² = 4 − 4(sin² y + cos² y) = 0`; then `cos x = cos z = cos y`, against strict decrease.

Source: https://math.stackexchange.com/questions/428748
-/

namespace OMA.S_mse_428748

theorem main : ∀ x y z : ℝ, Real.sin y - Real.sin x = Real.sin z - Real.sin y → 0 ≤ Real.sin z - Real.sin y → ¬ (Real.cos x - Real.cos y = Real.cos y - Real.cos z ∧ Real.cos y < Real.cos x) := by
  sorry

end OMA.S_mse_428748
