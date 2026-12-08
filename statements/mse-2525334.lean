import Mathlib

/-!
# Σ_{k=1}^{n} (k/n² − k²/n³) → 1/6

The question: evaluate `lim_{n→∞} Σ_{k=1}^{n} (k/n² − k²/n³)`. The limit is `1/6`: with `Σ k = n(n + 1)/2` and `Σ k² = n(n + 1)(2n + 1)/6`, the sum equals `1/6 − 1/(6n²)` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2525334
-/

namespace OMA.S_mse_2525334

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / (n : ℝ) ^ 2 - (k : ℝ) ^ 2 / (n : ℝ) ^ 3)) Filter.atTop (nhds (1 / 6)) := by
  sorry

end OMA.S_mse_2525334
