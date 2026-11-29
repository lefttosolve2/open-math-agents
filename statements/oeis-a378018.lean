import Mathlib

/-!
# Primes near multiples of primorials

Source: https://oeis.org/A378018
Credit: @stoyanov-x

OEIS A378018 lists primes of the form
`primorial(i) * m +- prime(i + 1)`, where `0 < m < prime(i + 1)` and the sign
may be either plus or minus. The source conjectures that the sequence is
infinite.
-/

namespace OMA.S_oeis_a378018

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The product of the first `i` primes. -/
noncomputable def primorial (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.range i, prime (j + 1)

/-- `p` is obtained by adding or subtracting the next prime to a multiple
strictly between two primorials. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ i m : ℕ,
    1 ≤ i ∧ 0 < m ∧ m < prime (i + 1) ∧
      ((p : ℤ) = (primorial i * m : ℕ) + (prime (i + 1) : ℕ) ∨
       (p : ℤ) = (primorial i * m : ℕ) - (prime (i + 1) : ℕ))

/-- **OEIS A378018 conjecture.** Infinitely many primes arise in this way. -/
theorem main : Set.Infinite {p : ℕ | isTerm p} := by
  sorry

end OMA.S_oeis_a378018
