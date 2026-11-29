import Mathlib

/-!
# A065306: the Goldbach permutation

Source: https://oeis.org/A065306
Credit: @gaudinfrederic

Definition (OEIS): take `A065305`, the triangular array
`T(n,k) = (prime(n) + prime(k)) / 2`, `n ≥ k ≥ 2`, of means of two odd
primes, cross out repetitions and subtract `2` from each term.

Conjecture (verbatim in the entry): "The sequence would be a
permutation of the naturals if Goldbach's conjecture holds (every even
integer n greater than two is the sum of two primes)." `main` states
the equivalent Goldbach-form claim: every `m ≥ 3` is a mean of two odd
primes, so the values `(p + q) / 2 - 2` exhaust the positive naturals.

## Encoding

* `(p + q) / 2 = m` with odd primes `p ≤ q` iff `p + q = 2 * m`;
  odd primes are used since `T(n,k)` is indexed from the second prime
  `3` on, and every `m ≥ 3` arises this way iff every even `2m ≥ 6`
  is a sum of two odd primes (for `2m = 4` the only witness `2 + 2`
  uses the even prime, which is why the range starts at `m = 3`).
-/

namespace OMA.S_oeis_a065306

/-- The claim in A065306 equivalent to the stated permutation property:
every `m ≥ 3` is the mean of two odd primes `p + q = 2 * m`, the
odd-prime form of the Goldbach conjecture quoted in the entry. -/
theorem main :
    ∀ m : ℕ, 3 ≤ m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Odd p ∧
      Odd q ∧ p + q = 2 * m := by
  sorry

end OMA.S_oeis_a065306
