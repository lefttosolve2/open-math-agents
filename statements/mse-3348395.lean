import Mathlib

/-!
# Primes p < q with p + q − pq + 1 = 0 are p = 2, q = 3

The question asks for primes `p < q` with `p + q − pq + 1 = 0`; the only solution is `p = 2`, `q = 3`.
Formalized here for natural primes, with the equation read in ℤ.

Source: https://math.stackexchange.com/questions/3348395
-/

namespace OMA.S_mse_3348395

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p < q → ((p : ℤ) + q - p * q + 1 = 0 ↔ p = 2 ∧ q = 3) := by
  sorry

end OMA.S_mse_3348395
