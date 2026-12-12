import Mathlib

/-!
# p^2 + pq is not a perfect square for primes p, q

The question asks to show that `p^2 + pq` is not a perfect square when `p` and `q` are primes.

Source: https://math.stackexchange.com/questions/4801233
-/

namespace OMA.S_mse_4801233

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → ¬ IsSquare (p ^ 2 + p * q) := by
  sorry

end OMA.S_mse_4801233
