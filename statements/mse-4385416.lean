import Mathlib

/-!
# Σ_{k=1}^{n} k/(k + n²) → 1/2

The question: find `lim_{n→∞} (1/(1 + n²) + 2/(2 + n²) + ⋯ + n/(n + n²))` (the book answer is `1/2`, by squeezing). The limit is `1/2`. For `n ≥ 1` and `1 ≤ k ≤ n`, `k/(n² + n) ≤ k/(k + n²) ≤ k/n²`, and `Σ_{k=1}^{n} k = n(n + 1)/2`, so the sum lies between `1/2` and `1/2 + 1/(2n)`.

Source: https://math.stackexchange.com/questions/4385416
-/

namespace OMA.S_mse_4385416

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (k + (n : ℝ) ^ 2)) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_mse_4385416
