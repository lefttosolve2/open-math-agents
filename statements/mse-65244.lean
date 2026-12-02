import Mathlib

/-!
# A Sophie Germain prime divides a Mersenne number

The question asks to show that if p ≡ 3 (mod 4) and q = 2p + 1 is prime then q divides 2^p - 1. It also asks for infinitely many primes p with 2^p - 1 composite, which is an open problem and is not formalized.
Formalized here: for every prime p with p % 4 = 3 such that 2p + 1 is prime, 2p + 1 divides 2^p - 1.

Source: https://math.stackexchange.com/questions/65244
-/

namespace OMA.S_mse_65244

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 → (2 * p + 1).Prime → (2 * p + 1) ∣ 2 ^ p - 1 := by
  sorry

end OMA.S_mse_65244
