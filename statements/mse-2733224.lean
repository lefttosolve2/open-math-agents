import Mathlib

/-!
# cos(n² + n)/n² → 0

The question: show that the sequence `aₙ = cos(n² + n)/n²` converges to `0`. Since `|cos| ≤ 1`, `|aₙ| ≤ 1/n²`, and `1/n² → 0`.

Source: https://math.stackexchange.com/questions/2733224
-/

namespace OMA.S_mse_2733224

theorem main : Filter.Tendsto (fun n : ℕ => Real.cos ((n : ℝ) ^ 2 + n) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2733224
