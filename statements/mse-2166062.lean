import Mathlib

/-!
# Infinitely many primes congruent to 5 mod 6

The question asks for a proof that there are infinitely many primes congruent to `5` modulo `6`.
Formalized here: the set of primes `q` with `q ≡ 5 (mod 6)` is infinite.

Source: https://math.stackexchange.com/questions/2166062
-/

namespace OMA.S_mse_2166062

theorem main : {q : ℕ | q.Prime ∧ q ≡ 5 [MOD 6]}.Infinite := by
  sorry

end OMA.S_mse_2166062
