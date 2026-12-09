import Mathlib

/-!
# (1 − 2 sin x)/sec x = cos 3x/(1 + 2 sin x)

The question: prove `(1 − 2sin x)/sec x = cos 3x/(1 + 2sin x)`. Stated where both sides are defined: `cos x ≠ 0` and `1 + 2sin x ≠ 0`, with `sec x = 1/cos x`. `(1 − 2sin x)cos x (1 + 2sin x) = cos x (1 − 4sin²x) = cos x (4cos²x − 3) = cos 3x`.

Source: https://math.stackexchange.com/questions/2803617
-/

namespace OMA.S_mse_2803617

theorem main : ∀ x : ℝ, Real.cos x ≠ 0 → 1 + 2 * Real.sin x ≠ 0 → (1 - 2 * Real.sin x) / (1 / Real.cos x) = Real.cos (3 * x) / (1 + 2 * Real.sin x) := by
  sorry

end OMA.S_mse_2803617
