import Mathlib

/-!
# sqrt(pq) is irrational for distinct primes p, q

The question asks to prove that if `p` and `q` are distinct primes, then `√(pq) ∉ ℚ`.

Source: https://math.stackexchange.com/questions/2266638
-/

namespace OMA.S_mse_2266638

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Irrational (Real.sqrt ((p : ℝ) * q)) := by
  sorry

end OMA.S_mse_2266638
