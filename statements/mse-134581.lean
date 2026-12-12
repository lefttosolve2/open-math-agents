import Mathlib

/-!
# √(x² + x) − √(x² − x) → 1 as x → ∞

The question: evaluate `lim_{x→∞} (√(x² + x) − √(x² − x))`, where splitting off `x` gave `0` and rationalising gave `1`. The limit is `1` (over real `x`). With `A = √(x² + x)` and `B = √(x² − x)`, for `x ≥ 1` one has `0 ≤ (x + 1/2 − A)·x ≤ 1/4` and `0 ≤ (x − 1/2 − B)·x ≤ 1/2`, so `|A − B − 1| ≤ 1/(2x)`.

Source: https://math.stackexchange.com/questions/134581
-/

namespace OMA.S_mse_134581

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt (x ^ 2 + x) - Real.sqrt (x ^ 2 - x)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_134581
