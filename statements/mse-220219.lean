import Mathlib

/-!
# x·ln((x + 1)/(x − 1)) → 2 as x → ∞

The question: find `lim_{x→∞} x·ln((x + 1)/(x − 1))`. The limit is `2`: with `1 − 1/y ≤ ln y ≤ y − 1` at `y = (x + 1)/(x − 1)`, for `x ≥ 2`, `2 − 2/(x + 1) ≤ x·ln((x + 1)/(x − 1)) ≤ 2 + 2/(x − 1)`.

Source: https://math.stackexchange.com/questions/220219
-/

namespace OMA.S_mse_220219

theorem main : Filter.Tendsto (fun x : ℝ => x * Real.log ((x + 1) / (x - 1))) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_220219
