import Mathlib

/-!
# The only n ≥ 1 with n^2 = 1 + (n - 1)! is n = 5

The question asks for all natural numbers `n ≥ 1` such that `n^2 = 1 + (n - 1)!`. The answer is `n = 5`.

Source: https://math.stackexchange.com/questions/3427795
-/

namespace OMA.S_mse_3427795

theorem main : {n : ℕ | 1 ≤ n ∧ n ^ 2 = 1 + Nat.factorial (n - 1)} = {5} := by
  sorry

end OMA.S_mse_3427795
