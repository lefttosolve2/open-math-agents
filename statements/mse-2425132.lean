import Mathlib

/-!
# n²/(n² − n − 5) → 1

The question: prove that the sequence `n²/(n² − n − 5)` converges to `1`. For `n ≥ 4` the term equals `1/(1 − 1/n − 5/n²)`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/2425132
-/

namespace OMA.S_mse_2425132

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - n - 5)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2425132
