import Mathlib

/-!
# A227281: First primes of arithmetic progressions of 5 primes each with the common difference 30.

Source: https://oeis.org/A227281
Credit: @moopmopper

Comment in the entry: The minimal possible difference in an AP-k is conjectured to be k# for
all k > 7.

Conventions:
* An AP-k is an arithmetic progression a, a + d, ..., a + (k-1)d of k primes with common
  difference d > 0 (a constant progression is not an AP-k).
* k# is the primorial of k, the product of all primes <= k (Mathlib `primorial k`); e.g.
  5# = 30, as in the entry's name.
* The minimal possible difference is k# is read as: k# is the least element of the set of
  common differences of AP-k's, i.e. some AP-k has difference exactly k#, and every AP-k has
  difference >= k#.
* The restriction k > 7 is the entry's. (It is needed: for k = 5 the AP-5 5, 11, 17, 23, 29
  has difference 6 < 5#, and for k = 7 the AP-7 7, 157, 307, 457, 607, 757, 907 has difference
  150 < 7#.)
* The sequence data themselves (first terms of AP-5's with difference 30) are not needed to
  state the claim.
-/

namespace OMA.S_oeis_a227281

/-- The common differences `d > 0` of arithmetic progressions `a, a + d, ..., a + (k - 1) * d`
all of whose `k` terms are prime (the AP-k's). -/
def apDifferences (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ a : ℕ, ∀ i < k, (a + i * d).Prime}

theorem main : ∀ k : ℕ, 7 < k → IsLeast (apDifferences k) (primorial k) := by
  sorry

end OMA.S_oeis_a227281
