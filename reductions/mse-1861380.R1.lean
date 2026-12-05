import OMAStatements.S_mse_1861380
import Mathlib

/-!
# Reduction mse-1861380.R1: powers of two as differences of primes, `n ≤ 19` and the open tail

The statement says that every power of two `2^n` is a difference `p - q` of primes `q < p`. The cut
separates a verified range, as the reduction `CollatzConjecture.collatz_conjecture.R2` of this
repository (credit @Twalways) does for the `3x + 1` problem.

* `H1`: `n ≤ 19`, a finite computation (all witnesses `p` lie below `1001 ^ 2`).
* `H2`: `n > 19`, the open tail.
-/

-- Reduction mse-1861380.R1 of mse-1861380
-- Credit: @gitprivclaude

namespace OMA.R_mse_1861380_R1

/-- `2^n` is a difference of two primes for `n ≤ 19`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 19 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

/-- `2^n` is a difference of two primes for `n > 19`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 19 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q = 2 ^ n

theorem main : H1 → H2 → type_of% @OMA.S_mse_1861380.main := by
  intro h1 h2 n
  by_cases c : n ≤ 19
  · exact h1 n c
  · exact h2 n (by omega)

end OMA.R_mse_1861380_R1
