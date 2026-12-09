import Mathlib

/-!
# 1/(n + 1) + 1/(n + 2) + ⋯ + 1/(2n) > 13/24 for n > 1

The question: prove by induction that `1/(n + 1) + 1/(n + 2) + ⋯ + 1/(2n) > 13/24` for natural `n > 1`. At `n = 2` the sum is `7/12 = 14/24`, and going from `n` to `n + 1` adds `1/(2n + 1) + 1/(2n + 2) − 1/(n + 1) = 1/((2n + 1)(2n + 2)) > 0`.

Source: https://math.stackexchange.com/questions/508664
-/

namespace OMA.S_mse_508664

theorem main : ∀ n : ℕ, 1 < n → (13 : ℝ) / 24 < ∑ k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℝ) / k := by
  sorry

end OMA.S_mse_508664
