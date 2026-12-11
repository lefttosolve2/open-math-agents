import Mathlib

/-!
# ∏ (2n − 1)/(2n) = 0

The question: prove `∏_{n=1}^∞ (2n − 1)/(2n) = 0`, i.e. the partial products tend to `0`. With `p_N` the partial product, induction gives `p_N² (2N + 1) ≤ 1`, because `(2N + 1)(2N + 3) ≤ (2N + 2)²`. So `p_N² → 0` and `p_N = √(p_N²) → 0`.

Source: https://math.stackexchange.com/questions/2179232
-/

namespace OMA.S_mse_2179232

theorem main : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ) - 1) / (2 * n))) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_2179232
