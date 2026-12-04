import Mathlib

/-!
# 5 divides 2^(n+1) + 3^(3n+1)

The question asks to prove that `5 ∣ 2ⁿ⁺¹ + 3³ⁿ⁺¹` for every natural number `n`.

Source: https://math.stackexchange.com/questions/500440
-/

namespace OMA.S_mse_500440

theorem main : ∀ n : ℕ, 5 ∣ 2 ^ (n + 1) + 3 ^ (3 * n + 1) := by
  sorry

end OMA.S_mse_500440
