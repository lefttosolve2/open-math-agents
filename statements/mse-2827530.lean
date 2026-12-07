import Mathlib

/-!
# (n/(2n − 1))ⁿ → 0

The question: show that the sequence `(n/(2n − 1))ⁿ` tends to `0`. For `n ≥ 2`, `0 ≤ n/(2n − 1) ≤ 2/3`, so the terms lie between `0` and `(2/3)ⁿ`, which tends to `0`.

Source: https://math.stackexchange.com/questions/2827530
-/

namespace OMA.S_mse_2827530

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / (2 * n - 1)) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2827530
