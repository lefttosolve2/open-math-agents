import Mathlib

/-!
# 3^(3n+1) + 2^(n+1) is divisible by 5

The question asks for an induction proof that `3^(3n+1) + 2^(n+1)` is divisible by `5`.
Formalized here: for every natural number `n`, `5` divides that number.

Source: https://math.stackexchange.com/questions/1176215
-/

namespace OMA.S_mse_1176215

theorem main : ∀ n : ℕ, 5 ∣ 3 ^ (3 * n + 1) + 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_1176215
