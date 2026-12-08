import Mathlib

/-!
# √(x + √x) − √(x − √x) → 1 as x → ∞

The question: evaluate `lim_{x→∞} (√(x + √x) − √(x − √x))`. The limit is `1`: with `s = √x ≥ 2`, `s + 1/2 − 1/s ≤ √(s² + s) ≤ s + 1/2` and `s − 1/2 − 1/s ≤ √(s² − s) ≤ s − 1/2`, so the difference lies in `[1 − 1/s, 1 + 1/s]`.

Source: https://math.stackexchange.com/questions/394517
-/

namespace OMA.S_mse_394517

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt (x + Real.sqrt x) - Real.sqrt (x - Real.sqrt x)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_394517
