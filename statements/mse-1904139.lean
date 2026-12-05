import Mathlib

/-!
# 31 divides 5^(n+1) + 6^(2n-1) for n ≥ 1

The question asks to prove by induction that `31 ∣ 5^(n+1) + 6^(2n-1)` for all `n ∈ ℕ`, with base case `n = 1`.

Source: https://math.stackexchange.com/questions/1904139
-/

namespace OMA.S_mse_1904139

theorem main : ∀ n : ℕ, 1 ≤ n → 31 ∣ 5 ^ (n + 1) + 6 ^ (2 * n - 1) := by
  sorry

end OMA.S_mse_1904139
