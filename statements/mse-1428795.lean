import Mathlib

/-!
# For a prime p there are no nonzero integers a, b with a² = p b²

The question: if `p` is prime, prove there are no nonzero integers `a, b` with `a² = p b²`. Such a pair would give `√p = |a|/|b|` rational, but `√p` is irrational for prime `p`.

Source: https://math.stackexchange.com/questions/1428795
-/

namespace OMA.S_mse_1428795

theorem main : ∀ p : ℕ, p.Prime → ¬ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a ^ 2 = (p : ℤ) * b ^ 2 := by
  sorry

end OMA.S_mse_1428795
