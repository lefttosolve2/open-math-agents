import Mathlib

/-!
# √x cos(x − x²)/(x + 1) → 0 as x → ∞

The question: prove `lim_{x→∞} √x cos(x − x²)/(x + 1) = 0`. For `x > 0`, `|√x cos(x − x²)/(x + 1)| ≤ √x/(x + 1) ≤ 1/√x`, and `1/√x → 0`.

Source: https://math.stackexchange.com/questions/2710309
-/

namespace OMA.S_mse_2710309

theorem main : Filter.Tendsto (fun x : ℝ => Real.sqrt x * Real.cos (x - x ^ 2) / (x + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2710309
