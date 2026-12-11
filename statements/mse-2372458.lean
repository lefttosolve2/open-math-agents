import Mathlib

/-!
# Infinitely many primes end in 1 or 9

The question asks to prove that there are infinitely many primes ending in either `1` or `9` (in base ten). Formalized: above every bound there is such a prime.

Source: https://math.stackexchange.com/questions/2372458
-/

namespace OMA.S_mse_2372458

theorem main : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p % 10 = 1 ∨ p % 10 = 9) := by
  sorry

end OMA.S_mse_2372458
