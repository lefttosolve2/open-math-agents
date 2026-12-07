import Mathlib

/-!
# 1·3·5⋯(2n − 1)/(2n)ⁿ → 0

The question: show `lim 1·3·5⋯(2n − 1)/(2n)ⁿ = 0`. The odd product is `∏_{i<n} (2i + 1)`. For `n = m + 1` the first factor is `1` and the other `m` factors are below `2n`, so the ratio is at most `1/(2n) ≤ 1/(n + 1)`; the case `n = 0` gives `1 ≤ 1`.

Source: https://math.stackexchange.com/questions/620673
-/

namespace OMA.S_mse_620673

theorem main : Filter.Tendsto (fun n : ℕ => (∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1)) / (2 * (n : ℝ)) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_620673
