import Mathlib

/-!
# (1 + 1/n²)ⁿ → 1

The question: prove `(1 + 1/n²)ⁿ → 1`. Stated for natural `n` (the `n = 0` term is `1`). `1 ≤ (1 + 1/n²)ⁿ ≤ (e^{1/n²})ⁿ = e^{n/n²} ≤ e^{1/n} → 1`; squeeze.

Source: https://math.stackexchange.com/questions/1562459
-/

namespace OMA.S_mse_1562459

theorem main : Filter.Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ) ^ 2) ^ n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1562459
