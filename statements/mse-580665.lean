import Mathlib

/-!
# ((n − 1)/(2n + 2))ⁿ → 0

The question: evaluate `lim_{n→∞} ((n − 1)/(2n + 2))ⁿ`. The limit is `0`. For `n ≥ 1`, `0 ≤ (n − 1)/(2n + 2) ≤ 1/2`, so the term lies between `0` and `(1/2)ⁿ`.

Source: https://math.stackexchange.com/questions/580665
-/

namespace OMA.S_mse_580665

theorem main : Filter.Tendsto (fun n : ℕ => (((n : ℝ) - 1) / (2 * n + 2)) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_580665
