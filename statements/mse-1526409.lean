import Mathlib

/-!
# 5 divides 3^(3n+1) + 2^(n+1)

The question asks to prove that `5` divides `3^(3n+1) + 2^(n+1)` for every natural number `n`.

Source: https://math.stackexchange.com/questions/1526409
-/

namespace OMA.S_mse_1526409

theorem main : ∀ n : ℕ, 5 ∣ 3 ^ (3 * n + 1) + 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_1526409
