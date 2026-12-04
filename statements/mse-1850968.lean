import Mathlib

/-!
# 64 divides 3^(2n+3) + 40n - 27

The question asks to prove by induction that `3²ⁿ⁺³ + 40n − 27` is divisible by `64` for all natural numbers `n`.
Formalized here with the expression taken in the integers.

Source: https://math.stackexchange.com/questions/1850968
-/

namespace OMA.S_mse_1850968

theorem main : ∀ n : ℕ, (64 : ℤ) ∣ 3 ^ (2 * n + 3) + 40 * (n : ℤ) - 27 := by
  sorry

end OMA.S_mse_1850968
