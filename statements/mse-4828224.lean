import Mathlib

/-!
# (2n² + 5n)/(n² + 2) → 2

The question: use the definition to show `lim_{n→∞} (2n² + 5n)/(n² + 2) = 2`. Sequences are indexed from `0`. `(2n² + 5n)/(n² + 2) − 2 = (5n − 4)/(n² + 2)`, which for `n ≥ 1` lies in `[0, 5/n]`.

Source: https://math.stackexchange.com/questions/4828224
-/

namespace OMA.S_mse_4828224

theorem main : Filter.Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 + 5 * n) / ((n : ℝ) ^ 2 + 2)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_mse_4828224
