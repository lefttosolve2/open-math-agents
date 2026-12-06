import Mathlib

/-!
# 4 sin(n²)/(3n) → 0

The question: prove `lim 4 sin(n²)/(3n) = 0`. Stated for the sequence over `n ∈ ℕ` (the `n = 0` term is `0` in Lean). `|4 sin(n²)/(3n)| ≤ 4/(3n) → 0`.

Source: https://math.stackexchange.com/questions/1829335
-/

namespace OMA.S_mse_1829335

theorem main : Filter.Tendsto (fun n : ℕ => 4 * Real.sin ((n : ℝ) ^ 2) / (3 * n)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1829335
