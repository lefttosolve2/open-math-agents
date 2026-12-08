import Mathlib

/-!
# ∏_{k=1}^{n} 2k/(2k + 1) → 0

The question: evaluate `lim_{n→∞} ∏_{k=1}^{n} 2k/(2k + 1)`. The limit is `0`. Since `2k/(2k + 1) ≤ (2k + 1)/(2k + 2)`, the square of the product is at most `∏ k/(k + 1) = 1/(n + 1)`, so the product is at most `√(1/(n + 1))`.

Source: https://math.stackexchange.com/questions/3540188
-/

namespace OMA.S_mse_3540188

theorem main : Filter.Tendsto (fun n : ℕ => ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ)) / (2 * k + 1)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_3540188
