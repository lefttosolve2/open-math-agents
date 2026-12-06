import Mathlib

/-!
# (cos 5x + cos 4x)/(1 − 2 cos 3x) = −cos 2x − cos x

The question: show `(cos 5x + cos 4x)/(1 − 2 cos 3x) = −cos 2x − cos x`. Stated where `1 − 2 cos 3x ≠ 0`. With `cos 5x = cos(3x + 2x)`, `cos 4x = cos(3x + x)`, `cos 2x = cos(3x − x)` and `cos x = cos(3x − 2x)` expanded, `(−cos 2x − cos x)(1 − 2 cos 3x) = cos 5x + cos 4x`.

Source: https://math.stackexchange.com/questions/1286465
-/

namespace OMA.S_mse_1286465

theorem main : ∀ x : ℝ, 1 - 2 * Real.cos (3 * x) ≠ 0 → (Real.cos (5 * x) + Real.cos (4 * x)) / (1 - 2 * Real.cos (3 * x)) = -Real.cos (2 * x) - Real.cos x := by
  sorry

end OMA.S_mse_1286465
