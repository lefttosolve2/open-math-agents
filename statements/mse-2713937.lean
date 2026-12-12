import Mathlib

/-!
# pq / ((p-1)(q-1)) < 2 for distinct odd primes

For distinct odd primes `p` and `q`: `pq / ((p - 1)(q - 1)) < 2`.

Source: https://math.stackexchange.com/questions/2713937
-/

namespace OMA.S_mse_2713937

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Odd p → Odd q → ((p : ℝ) * q) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) < 2 := by
  sorry

end OMA.S_mse_2713937
