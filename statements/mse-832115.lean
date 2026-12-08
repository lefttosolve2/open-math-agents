import Mathlib

/-!
# √(4x² + 3x) − 2x → 3/4 as x → ∞

The question: find `lim_{x→∞} (√(4x² + 3x) − 2x)`. The limit is `3/4`: for `x ≥ 1`, `2x + 3/4 − 1/x ≤ √(4x² + 3x) ≤ 2x + 3/4`, by comparing squares.

Source: https://math.stackexchange.com/questions/832115
-/

namespace OMA.S_mse_832115

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt (4 * x ^ 2 + 3 * x) - 2 * x) Filter.atTop (nhds (3 / 4)) := by
  sorry

end OMA.S_mse_832115
