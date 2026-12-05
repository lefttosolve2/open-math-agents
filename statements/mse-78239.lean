import Mathlib

/-!
# gcd(2^a + 1, 2^b + 1) = 3 for odd coprime a and b

The question: prove that if `a` and `b` are odd, coprime numbers, then `gcd(2^a + 1, 2^b + 1) = 3`. Both numbers are divisible by `3`, and their gcd divides `gcd(2^(2a) − 1, 2^(2b) − 1) = 2^(2·gcd(a,b)) − 1 = 3`.

Source: https://math.stackexchange.com/questions/78239
-/

namespace OMA.S_mse_78239

theorem main : ∀ a b : ℕ, Odd a → Odd b → Nat.Coprime a b → Nat.gcd (2 ^ a + 1) (2 ^ b + 1) = 3 := by
  sorry

end OMA.S_mse_78239
