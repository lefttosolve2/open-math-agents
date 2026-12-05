import Mathlib

/-!
# 7 ∣ 3ⁿ + 4n + 1 ⟺ n mod 42 ∈ {4, 8, 13, 21, 23, 24}

The question: the number `3ⁿ + 4n + 1` is divisible by `7`; find the remainder of `n` when divided by `42`. The asker found the remainders `4, 8, 13, 21, 23, 24`; formalized as: `7 ∣ 3ⁿ + 4n + 1` exactly when `n mod 42` is one of these six values.

Source: https://math.stackexchange.com/questions/3278340
-/

namespace OMA.S_mse_3278340

theorem main : ∀ n : ℕ, 7 ∣ 3 ^ n + 4 * n + 1 ↔ n % 42 = 4 ∨ n % 42 = 8 ∨ n % 42 = 13 ∨ n % 42 = 21 ∨ n % 42 = 23 ∨ n % 42 = 24 := by
  sorry

end OMA.S_mse_3278340
