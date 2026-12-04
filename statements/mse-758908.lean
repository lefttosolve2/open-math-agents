import Mathlib

/-!
# gcd(2n + 1, 9n + 4) = 1 for every natural n

The question asks to prove that for all natural numbers `n`, `gcd(2n + 1, 9n + 4) = 1`.

Source: https://math.stackexchange.com/questions/758908
-/

namespace OMA.S_mse_758908

theorem main : ∀ n : ℕ, Nat.gcd (2 * n + 1) (9 * n + 4) = 1 := by
  sorry

end OMA.S_mse_758908
