import Mathlib

/-!
# 48 divides p^4 - q^4 for all primes p, q > 3

The question asks to prove that `48 ∣ p^4 - q^4` for all primes `p, q > 3`.

Source: https://math.stackexchange.com/questions/1161433
-/

namespace OMA.S_mse_1161433

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q → (48 : ℤ) ∣ (p : ℤ) ^ 4 - (q : ℤ) ^ 4 := by
  sorry

end OMA.S_mse_1161433
