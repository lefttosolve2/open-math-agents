import Mathlib

/-!
# If primes p, q, r have product 19 times their sum, then p² + q² + r² = 491

The question (olympiad): `p, q, r` are primes whose product is `19` times their sum; find `p² + q² + r²`. The answer is `491`. One of the primes is `19`; the other two then satisfy `qr = 19 + q + r`, i.e. `(q − 1)(r − 1) = 20`, whose only prime solution is `{3, 11}`, and `19² + 3² + 11² = 491`.

Source: https://math.stackexchange.com/questions/821410
-/

namespace OMA.S_mse_821410

theorem main : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p * q * r = 19 * (p + q + r) → p ^ 2 + q ^ 2 + r ^ 2 = 491 := by
  sorry

end OMA.S_mse_821410
