import Mathlib

/-!
# If the sum of positive integers a and b is prime, then gcd(a, b) = 1

The question: prove that if the sum of positive integers `a` and `b` is a prime, then `gcd(a, b) = 1`. The gcd divides `a + b`, so it is `1` or `a + b`; it cannot be `a + b` because it is at most `a < a + b`.

Source: https://math.stackexchange.com/questions/181505
-/

namespace OMA.S_mse_181505

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → (a + b).Prime → Nat.gcd a b = 1 := by
  sorry

end OMA.S_mse_181505
