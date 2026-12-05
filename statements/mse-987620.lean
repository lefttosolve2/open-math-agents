import Mathlib

/-!
# If P and Q are distinct primes then √(PQ) is irrational

The question asks: `P` and `Q` are two distinct prime numbers; prove that `√(PQ)` is irrational.

Source: https://math.stackexchange.com/questions/987620
-/

namespace OMA.S_mse_987620

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Irrational (Real.sqrt ((p : ℝ) * q)) := by
  sorry

end OMA.S_mse_987620
