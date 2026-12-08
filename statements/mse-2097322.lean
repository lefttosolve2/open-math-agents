import Mathlib

/-!
# Σ_{k=1}^{n} (√(1 + k/n²) − 1) → 1/4

The question: find `lim_{n→∞} Σ_{k=1}^{n} (√(1 + k/n²) − 1)`. The limit is `1/4`: for `0 ≤ t ≤ 1`, `t/2 − t²/8 ≤ √(1 + t) − 1 ≤ t/2`; with `t = k/n² ≤ 1/n`, `t²/8 ≤ k/(8n³)`, and `Σ_{k=1}^{n} k = n(n + 1)/2`, so the sum lies between `1/4 + 1/(4n) − 1/(16n) − 1/(16n²)` and `1/4 + 1/(4n)`.

Source: https://math.stackexchange.com/questions/2097322
-/

namespace OMA.S_mse_2097322

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (Real.sqrt (1 + (k : ℝ) / (n : ℝ) ^ 2) - 1)) Filter.atTop (nhds (1 / 4)) := by
  sorry

end OMA.S_mse_2097322
