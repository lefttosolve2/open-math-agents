import Mathlib

/-!
# For primes p, q, r other than 3, 3 divides p^2 + q^2 + r^2

The question asks for a proof that if `p, q, r` are primes other than `3` then `3 ∣ p² + q² + r²`.
Formalized here: for primes `p q r` all different from `3`, `3 ∣ p ^ 2 + q ^ 2 + r ^ 2`.

Source: https://math.stackexchange.com/questions/485359
-/

namespace OMA.S_mse_485359

theorem main : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ 3 → q ≠ 3 → r ≠ 3 → 3 ∣ p ^ 2 + q ^ 2 + r ^ 2 := by
  sorry

end OMA.S_mse_485359
