import Mathlib

/-!
# 4 ∣ 5^{3n} + 7^{2n−1} for n ≥ 1

The question asks to prove that `5^{3n} + 7^{2n−1}` is divisible by `4` for all `n ∈ ℕ`.
Formalized here for natural `n ≥ 1` (the base case in the question is `n = 1`, and `2n − 1` needs `n ≥ 1`).

Source: https://math.stackexchange.com/questions/1615952
-/

namespace OMA.S_mse_1615952

theorem main : ∀ n : ℕ, 1 ≤ n → 4 ∣ 5 ^ (3 * n) + 7 ^ (2 * n - 1) := by
  sorry

end OMA.S_mse_1615952
