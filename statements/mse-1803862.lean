import Mathlib

/-!
# 1·5 + 2·6 + ⋯ + n(n + 4) = n(n + 1)(2n + 13)/6

The question asks to prove by induction that for `n ≥ 1`, `1 × 5 + 2 × 6 + 3 × 7 + ⋯ + n(n + 4) = n(n + 1)(2n + 13)/6`.
Formalized here over `ℚ` (the identity also holds for `n = 0`, where both sides are `0`).

Source: https://math.stackexchange.com/questions/1803862
-/

namespace OMA.S_mse_1803862

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) * (k + 4)) = (n : ℚ) * (n + 1) * (2 * n + 13) / 6 := by
  sorry

end OMA.S_mse_1803862
