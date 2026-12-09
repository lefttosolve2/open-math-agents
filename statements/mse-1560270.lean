import Mathlib

/-!
# pᵢpᵢ₊₁ + 2 is not always prime for consecutive odd primes

The question: for the odd primes `3, 5, 7, 11, 13, …` in order, is `pᵢpᵢ₊₁ + 2` always prime? The answer is no, stated as the negation of "for consecutive odd primes `p < q` (no prime strictly between), `pq + 2` is prime". The pair `11, 13` gives `145 = 5 · 29`.

Source: https://math.stackexchange.com/questions/1560270
-/

namespace OMA.S_mse_1560270

theorem main : ¬ ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → (p * q + 2).Prime := by
  sorry

end OMA.S_mse_1560270
