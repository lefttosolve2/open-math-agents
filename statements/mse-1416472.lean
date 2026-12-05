import Mathlib

/-!
# 1^2 + ... + (n-1)^2 < n^3/3 < 1^2 + ... + n^2

The question asks to prove `1^2 + 2^2 + ... + (n-1)^2 < n^3/3 < 1^2 + 2^2 + ... + n^2`.
Formalized here for every natural `n ≥ 1` (at `n = 0` both sides are `0`), with rational values; the left sum is over `0 ≤ k < n`, whose `k = 0` term is `0`.

Source: https://math.stackexchange.com/questions/1416472
-/

namespace OMA.S_mse_1416472

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, (k : ℚ) ^ 2 < (n : ℚ) ^ 3 / 3 ∧ (n : ℚ) ^ 3 / 3 < ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ 2 := by
  sorry

end OMA.S_mse_1416472
