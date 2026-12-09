import Mathlib

/-!
# (4ⁿ + 9n²)^(1/n) → 4

The question: prove `lim_{n→∞} (4ⁿ + 9n²)^(1/n) = 4`. For `n ≥ 1`, `4ⁿ ≤ 4ⁿ + 9n² ≤ 10·4ⁿ` (as `n² ≤ 4ⁿ`), so the `n`-th root lies between `4` and `10^(1/n)·4 → 4`.

Source: https://math.stackexchange.com/questions/125523
-/

namespace OMA.S_mse_125523

theorem main : Filter.Tendsto (fun n : ℕ => ((4 : ℝ) ^ n + 9 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ))) Filter.atTop (nhds 4) := by
  sorry

end OMA.S_mse_125523
