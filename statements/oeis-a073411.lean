import Mathlib

/-!
# A073411: cototient(x) - 1 where x are the odd semiprimes (i.e., x are odd terms in A001358).

Source: https://oeis.org/A073411
Credit: @marcomarchesi

Conjecture (OEIS comment by Benoit Cloitre, Aug 23 2002):
If the Goldbach conjecture is true, all even numbers appear at least once in the sequence
since pq - phi(pq) - 1 = p + q.

Conventions:
- Offset 1 (`a 1 = 2`, `a 2 = 6`, `a 3 = 8`, `a 4 = 4`, ...): `A046315 n` is the `n`-th odd
  semiprime (`Odd x` and `x = p * q` for primes `p, q`, not necessarily distinct), indexed via
  `Nat.nth IsOddSemiprime (n - 1)` for `1 ≤ n`.
- `cototient(x) = x - Nat.totient x` (`A051953`).
- "all even numbers" means all positive even natural numbers (`0 < m` and `Even m`), since for
  every odd semiprime `x ≥ 9` we have `x - Nat.totient x - 1 ≥ 2`.
- "the Goldbach conjecture" is the standard statement that every even integer `n > 2` is the
  sum of two primes `p + q`.
-/

namespace OMA.S_oeis_a073411

/-- An odd semiprime (`A046315`): an odd natural number that is the product of two primes
(not necessarily distinct). -/
def IsOddSemiprime (x : ℕ) : Prop :=
  Odd x ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x = p * q

/-- `A046315 n` (for `n ≥ 1`): the `n`-th odd semiprime. -/
noncomputable def oddSemiprime (n : ℕ) : ℕ :=
  Nat.nth IsOddSemiprime (n - 1)

/-- `A073411 n` (for `n ≥ 1`): `cototient(x) - 1` for `x = A046315 n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  let x := oddSemiprime n
  x - Nat.totient x - 1

/-- The Goldbach conjecture: every even natural number `n > 2` is a sum of two primes. -/
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

/-- Conditional conjecture from the OEIS A073411 comment: if the Goldbach conjecture holds,
every positive even natural number appears at least once in `A073411`. -/
theorem main :
    GoldbachConjecture → ∀ m : ℕ, 0 < m → Even m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a073411
