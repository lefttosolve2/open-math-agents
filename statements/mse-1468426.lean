import Mathlib

/-!
# Infinitely many primes congruent to 1 modulo n

The question asks for a proof that for any fixed `n > 1` there are infinitely many primes `p ≡ 1 (mod n)`.
Formalized here: for `n > 1`, the set of primes `p` with `p ≡ 1 [MOD n]` is infinite.

Source: https://math.stackexchange.com/questions/1468426
-/

namespace OMA.S_mse_1468426

theorem main : ∀ n : ℕ, 1 < n → {p : ℕ | p.Prime ∧ p ≡ 1 [MOD n]}.Infinite := by
  sorry

end OMA.S_mse_1468426
