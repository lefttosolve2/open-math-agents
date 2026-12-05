import Mathlib

/-!
# n/(n² + 1) → 0

The question: prove that the sequence `n/(n² + 1)` converges to `0`. Since `0 ≤ n/(n² + 1) ≤ 2/(n + 1)` (equivalent to `n² − n + 2 ≥ 0`) and `2/(n + 1) → 0`, squeeze.

Source: https://math.stackexchange.com/questions/948726
-/

namespace OMA.S_mse_948726

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) ^ 2 + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_948726
