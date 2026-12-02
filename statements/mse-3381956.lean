import Mathlib

/-!
# 3^(3n) + 3^(2n) + 3^n + 1 is divisible by 4

The question asks for a proof that `3^(3n) + 3^(2n) + 3^n + 1` is divisible by `4`.
Formalized here: for every natural number `n`, `4` divides that number.

Source: https://math.stackexchange.com/questions/3381956
-/

namespace OMA.S_mse_3381956

theorem main : ∀ n : ℕ, 4 ∣ 3 ^ (3 * n) + 3 ^ (2 * n) + 3 ^ n + 1 := by
  sorry

end OMA.S_mse_3381956
