import Mathlib

/-!
# For primes p ≥ q ≥ 5, 24 divides p^2 - q^2

The question asks: if `p ≥ q ≥ 5` are both prime, prove that `24` divides `p^2 - q^2`.
Formalized here over the naturals (the difference is nonnegative since `q ≤ p`).

Source: https://math.stackexchange.com/questions/507451
-/

namespace OMA.S_mse_507451

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → 5 ≤ q → 24 ∣ p ^ 2 - q ^ 2 := by
  sorry

end OMA.S_mse_507451
