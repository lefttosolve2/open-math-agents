import Mathlib

/-!
# x − x·cos(4/x) → 0 as x → ∞

The question: determine `lim_{x→∞} (x − x cos(4/x))`. The limit is `0`: for `x > 0`, `0 ≤ x(1 − cos(4/x)) ≤ x·(4/x)²/2 = 8/x`, using `1 − y²/2 ≤ cos y ≤ 1`.

Source: https://math.stackexchange.com/questions/980102
-/

namespace OMA.S_mse_980102

theorem main : Filter.Tendsto (fun x : ℝ => x - x * Real.cos (4 / x)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_980102
