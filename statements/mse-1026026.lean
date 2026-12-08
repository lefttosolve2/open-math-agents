import Mathlib

/-!
# (1·2·3 + 2·3·4 + ⋯ + n(n + 1)(n + 2))/(1² + 2² + ⋯ + n²)² → 0

The question: evaluate `lim_{n→∞} (1·2·3 + 2·3·4 + ⋯ + n(n + 1)(n + 2))/(1² + 2² + ⋯ + n²)²`. The limit is `0`: the numerator is `n(n + 1)(n + 2)(n + 3)/4` and the denominator `(n(n + 1)(2n + 1)/6)²`, so for `n ≥ 1` the quotient is at most `27/n`.

Source: https://math.stackexchange.com/questions/1026026
-/

namespace OMA.S_mse_1026026

theorem main : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k + 1) * (k + 2)) / (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) ^ 2) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_1026026
