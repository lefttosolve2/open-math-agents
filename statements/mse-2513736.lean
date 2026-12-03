import Mathlib

/-!
# gcd(2a^2 + 29a + 65, a + 13) for an odd multiple a of 1183

Given that `a` is an odd multiple of `1183`, the greatest common divisor of `2a^2 + 29a + 65` and
`a + 13` is `26`. Here `a = 1183 (2k + 1)`.

Source: https://math.stackexchange.com/questions/2513736
-/

namespace OMA.S_mse_2513736

theorem main : ∀ k : ℕ, Nat.gcd (2 * (1183 * (2 * k + 1)) ^ 2 + 29 * (1183 * (2 * k + 1)) + 65)
    (1183 * (2 * k + 1) + 13) = 26 := by
  sorry

end OMA.S_mse_2513736
