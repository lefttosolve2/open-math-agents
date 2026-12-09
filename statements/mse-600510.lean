import Mathlib

/-!
# Σ_{k=1}^{n} 1/√(n² + k) → 1 and (1 + ²ⁿ√2 + ⋯ + ⁿ√n)/n → 1

The question: (1) `lim_{n→∞} Σ_{k=1}^{n} 1/√(n² + k)` and (2) `lim_{n→∞} (1 + 2^(1/n) + ⋯ + n^(1/n))/n`; both are `1`. (1): for `1 ≤ k ≤ n`, `n ≤ √(n² + k) ≤ n + 1`, so the sum lies in `[n/(n + 1), 1]`. (2): `1 ≤ k^(1/n) ≤ n^(1/n)` and `n^(1/n) → 1`. The `n`-th root is the real power `rpow`, and the average is written `(1/n)·Σ`.

Source: https://math.stackexchange.com/questions/600510
-/

namespace OMA.S_mse_600510

theorem main : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + k)) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_600510
