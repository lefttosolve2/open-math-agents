import Mathlib

/-!
# n/(n³ + 1) → 0

The question: prove `lim_{n→∞} n/(n³ + 1) = 0`. Stated for the sequence over `n ∈ ℕ`. `0 ≤ n/(n³ + 1) ≤ 1/n` (for `n ≥ 1`, `n² ≤ n³ + 1`; at `n = 0` both are `0` in Lean), and `1/n → 0`.

Source: https://math.stackexchange.com/questions/1848908
-/

namespace OMA.S_mse_1848908

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) ^ 3 + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1848908
