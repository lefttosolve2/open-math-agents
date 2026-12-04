import Mathlib

/-!
# For odd positive a, b: gcd(2^a + 1, 2^gcd(a,b) - 1) = 1

The question asks: let `a` and `b` be odd positive integers; prove that `gcd(2^a + 1, 2^gcd(a,b) - 1) = 1`.

Source: https://math.stackexchange.com/questions/1838130
-/

namespace OMA.S_mse_1838130

theorem main : ∀ a b : ℕ, Odd a → Odd b → Nat.gcd (2 ^ a + 1) (2 ^ (Nat.gcd a b) - 1) = 1 := by
  sorry

end OMA.S_mse_1838130
