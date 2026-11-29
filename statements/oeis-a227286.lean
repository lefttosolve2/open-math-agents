import Mathlib

/-!
# OEIS A227286: first primes of 13-term prime arithmetic progressions with difference 30030

Source: https://oeis.org/A227286
Credit: @trnorga

A227286 lists the first primes `p` of arithmetic progressions of 13 primes with the common
difference 30030 = 13# = 2*3*5*7*11*13. The entry records the conjecture that the minimal
possible common difference of an arithmetic progression of `k` primes (an AP-k) is `k#`, the
product of all primes `<= k`, for all `k > 7`. The general statement is formalized under
A227283; here we state the case `k = 13` of this sequence: 30030 is the least positive `d`
for which some prime `p` has `p, p + d, ..., p + 12 d` all prime.

Conventions: an AP-13 of primes with difference `d` is given by its first term `p` with
`(p + i * d).Prime` for all `i < 13`; the common difference is required to be positive
(`d > 0`), so the thirteen terms are distinct. `IsLeast s a` is the assertion that `a` is a
member of `s` and is at most every member of `s`.

The data of the entry begins `14933623, 2085471361, 132420258931, ...`: for each of these
first terms `p` the thirteen numbers `p + i * 30030`, `i = 0, ..., 12`, were checked to be
prime, so `30030` does belong to the set below. The claim that no smaller difference works is
the conjecture; it is not proved here.
-/

namespace OMA.S_oeis_a227286

/-- `d` is the common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

/-- Conjecture (OEIS A227286, the case `k = 13` of the entry's conjecture for all `k > 7`):
`30030 = 13#` is the least positive common difference of an arithmetic progression of 13
primes. -/
theorem main : IsLeast {d : ℕ | IsAPDiff 13 d} 30030 := by
  sorry

end OMA.S_oeis_a227286
