import Mathlib

/-!
# p^q + q^p is congruent to p + q mod pq

The question asks for a proof that `p^q + q^p ≡ p + q (mod pq)`, for distinct primes `p` and `q`.
Formalized here.

Source: https://math.stackexchange.com/questions/745992
-/

namespace OMA.S_mse_745992

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ^ q + q ^ p ≡ p + q [MOD p * q] := by
  sorry

end OMA.S_mse_745992
