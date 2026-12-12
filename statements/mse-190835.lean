import Mathlib

/-!
# (1/n³) Σ_{k=1}^{n−1} k² → 1/3

The question: compute `lim_{n→∞} (1/n³) Σ_{k=1}^{n−1} k²`. The limit is `1/3`. For `n ≥ 1`, `Σ_{k=1}^{n−1} k² = (n − 1)n(2n − 1)/6`, so the term equals `1/3 − 1/(2n) + 1/(6n²)`.

Source: https://math.stackexchange.com/questions/190835
-/

namespace OMA.S_mse_190835

theorem main : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 3 * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ 2) Filter.atTop (nhds (1 / 3)) := by
  sorry

end OMA.S_mse_190835
