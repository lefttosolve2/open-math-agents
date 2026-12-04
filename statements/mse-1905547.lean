import Mathlib

/-!
# If p ≡ 2 (mod 3) is prime and x^3 ≡ 1 (mod p) then x ≡ 1 (mod p)

The question asks: let `p` be a prime of the form `3k+2`; show that if `x^3 ≡ 1 (mod p)` then `x ≡ 1 (mod p)`.
Formalized here for natural primes `p` with `p % 3 = 2` and integer `x`.

Source: https://math.stackexchange.com/questions/1905547
-/

namespace OMA.S_mse_1905547

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 2 → ∀ x : ℤ, x ^ 3 ≡ 1 [ZMOD p] → x ≡ 1 [ZMOD p] := by
  sorry

end OMA.S_mse_1905547
