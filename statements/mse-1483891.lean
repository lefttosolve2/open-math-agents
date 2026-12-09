import Mathlib

/-!
# The sum of two consecutive primes is never twice a prime

The question asks to show that the sum of two consecutive primes is never twice a prime. Consecutive primes `p < q` means no prime lies strictly between them; then `(p + q)/2` lies strictly between `p` and `q`.

Source: https://math.stackexchange.com/questions/1483891
-/

namespace OMA.S_mse_1483891

theorem main : ∀ p q r : ℕ, p.Prime → q.Prime → p < q → (∀ m : ℕ, p < m → m < q → ¬ m.Prime) → r.Prime → p + q ≠ 2 * r := by
  sorry

end OMA.S_mse_1483891
