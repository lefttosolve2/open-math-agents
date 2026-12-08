import Mathlib

/-!
# A363059: Numbers k such that the number of divisors of k^2 equals the number of divisors of phi(k), where phi is the Euler totient function

Source: https://oeis.org/A363059
Credit: @moopmopper

Comment in the entry: Amroune et al. (2023) characterize solutions to this equation and prove
that Dickson's conjecture implies that this sequence is infinite.

Conventions:
* The open claim formalized is the one the comment points to: the sequence is infinite
  (proved there only conditionally on Dickson's conjecture).
* Terms are positive integers k (offset 1, first term 1): `0 < k`. (k = 0 is excluded; with
  Mathlib's conventions it would satisfy the equation vacuously, as `Nat.divisors 0 = ∅`, but
  it does not affect infinitude.)
* The number of divisors of m is `(Nat.divisors m).card` (A000005), and phi is
  `Nat.totient`.
* Sanity check: the k <= 13634 satisfying the equation, computed directly from this
  definition, are exactly the 45 terms in the entry's data 1, 5, 57, 74, 202, ..., 13634.
-/

namespace OMA.S_oeis_a363059

/-- The terms of A363059: positive integers `k` with `d(k ^ 2) = d(φ(k))`, where `d` counts
divisors. -/
def A363059 : Set ℕ :=
  {k | 0 < k ∧ (Nat.divisors (k ^ 2)).card = (Nat.divisors (Nat.totient k)).card}

theorem main : A363059.Infinite := by
  sorry

end OMA.S_oeis_a363059
