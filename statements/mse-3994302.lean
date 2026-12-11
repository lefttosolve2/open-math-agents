import Mathlib

/-!
# Infinitely many primes congruent to 1 modulo n

The question asks about primes congruent to `1` modulo `n`.
Formalized here: for every positive `n` there are infinitely many primes `p` with `p ≡ 1 [MOD n]`.

Source: https://math.stackexchange.com/questions/3994302
-/

namespace OMA.S_mse_3994302

theorem main : ∀ n : ℕ, n ≠ 0 → Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 1 [MOD n]} := by
  sorry

end OMA.S_mse_3994302
