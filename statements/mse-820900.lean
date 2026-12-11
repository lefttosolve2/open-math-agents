import Mathlib

/-!
# a^p + b^p ≡ (a + b)^p mod p for a prime p

The question asks to prove that `a^n + b^n ≡ (a + b)^n (mod n)` if `n` is prime and `a, b` are integers.

Source: https://math.stackexchange.com/questions/820900
-/

namespace OMA.S_mse_820900

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → a ^ p + b ^ p ≡ (a + b) ^ p [ZMOD p] := by
  sorry

end OMA.S_mse_820900
