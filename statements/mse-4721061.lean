import Mathlib

/-!
# 1 − x + x² − ⋯ + x²ⁿ > 0 for every real x

The question: prove `∑_{j=0}^{2n} (−x)^j > 0` for all real `x` and natural `n`. With `t = −x`: for `t ≥ 0` the sum is at least its first term `1`; for `t < 0`, `(∑ tʲ)(t − 1) = t^(2n+1) − 1 < 0` and `t − 1 < 0`, so the sum is positive.

Source: https://math.stackexchange.com/questions/4721061
-/

namespace OMA.S_mse_4721061

theorem main : ∀ (x : ℝ) (n : ℕ), 0 < ∑ j ∈ Finset.range (2 * n + 1), (-x) ^ j := by
  sorry

end OMA.S_mse_4721061
