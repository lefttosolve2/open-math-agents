import Mathlib

/-!
# (n³ − 3)/(2n² + n − 1) → ∞

The question: find the limit of the sequence `(n³ − 3)/(2n² + n − 1)`. The sequence tends to `+∞`. For `n ≥ 2` the denominator is positive and the term is at least `n/6`.

Source: https://math.stackexchange.com/questions/2914728
-/

namespace OMA.S_mse_2914728

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 3 - 3) / (2 * (n : ℝ) ^ 2 + n - 1)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mse_2914728
