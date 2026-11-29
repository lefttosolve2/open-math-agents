import Mathlib

/-!
# Repeatedly appending a single digit to two consecutive primes

Source: https://oeis.org/A174031
Credit: @stoyanov-x

For each `n`, OEIS A174031 gives the least positive integer `k` such that the
decimal concatenation `prime(n) // prime(n+1) // k` is prime. The source
conjectures that the value `1` occurs infinitely often.
-/

namespace OMA.S_oeis_a174031

/-- Decimal concatenation of two positive natural numbers. -/
def concat (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 b) ++ Nat.digits 10 a)

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The double concatenation `prime(n) // prime(n+1) // k`. -/
noncomputable def doubleConcat (n k : ℕ) : ℕ :=
  concat (concat (prime n) (prime (n + 1))) k

/-- OEIS A174031: the least positive `k` making the double concatenation
prime. The surrounding arithmetic-progression result guarantees existence. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (doubleConcat n k).Prime}

/-- **OEIS A174031 conjecture.** The appended digit `1` works as the least
choice infinitely often. -/
theorem main : Set.Infinite {n : ℕ | a n = 1} := by
  sorry

end OMA.S_oeis_a174031
