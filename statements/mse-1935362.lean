import Mathlib

/-!
# gcd(8^n, 4^n + 2^n + 1) = 1

The question asks to show that for all natural numbers `n`, `gcd(8ⁿ, 4ⁿ + 2ⁿ + 1) = 1`.

Source: https://math.stackexchange.com/questions/1935362
-/

namespace OMA.S_mse_1935362

theorem main : ∀ n : ℕ, Nat.gcd (8 ^ n) (4 ^ n + 2 ^ n + 1) = 1 := by
  sorry

end OMA.S_mse_1935362
