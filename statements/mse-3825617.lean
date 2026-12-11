import Mathlib

/-!
# The sum of two odd primes is even

The question asks to show that the sum of any two prime numbers other than `2` is even.
Formalized here: for primes `p q` both different from `2`, `Even (p + q)`.

Source: https://math.stackexchange.com/questions/3825617
-/

namespace OMA.S_mse_3825617

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → Even (p + q) := by
  sorry

end OMA.S_mse_3825617
