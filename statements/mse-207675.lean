import Mathlib

/-!
# 1/(n+1) + 1/(n+2) + ⋯ + 1/(2n) < 25/36

The question asks to prove by induction that `1/(n+1) + 1/(n+2) + ⋯ + 1/(2n) < 25/36` for `n ≥ 1`. The sum is written as `Σ_{k=0}^{n-1} 1/(n + k + 1)`.

Source: https://math.stackexchange.com/questions/207675
-/

namespace OMA.S_mse_207675

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + k + 1) < 25 / 36 := by
  sorry

end OMA.S_mse_207675
