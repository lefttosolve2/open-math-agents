import Mathlib

/-!
# A161795: The multiplicity of successive elements of sequence A005250 (increasing prime
gaps) as they occur in A161794, the largest prime gap less than (n+1)^2.

Source: https://oeis.org/A161795
Credit: @tijs

The entry is a definition (multiplicities of record prime gaps); its only mathematical
remark is:

  Sequence A161794 suggests the size of prime gaps grows slower than the size of square
  intervals, lending credence to Legendre's conjecture.

A161794(n) is the largest gap between consecutive primes below (n+1)^2, and the n-th square
interval [n^2, (n+1)^2] has length (n+1)^2 - n^2 = 2n+1. The remark compares the growth of
these two quantities. Read literally, 'grows slower than' means that the quotient tends to
zero, which is what `main` states. No constant is invented: the denominator is exactly the
length of the square interval.

The statement is a genuine conjecture. It follows from Cramer's conjecture on prime gaps,
but it is open unconditionally: even the best known bound on prime gaps, that a gap below x
is smaller than x^0.525 (Baker-Harman-Pintz), only gives gaps below (n+1)^2 of size
O(n^1.05), which is larger than 2n+1. It also implies Legendre's conjecture asymptotically,
which is the connection the source draws.

Conventions:
* `maxPrimeGapBelow N` is the largest `q - p` over pairs `p < q` of consecutive primes
  below `N`; it is `0` when there is no such pair, as for `N = 1`.
* `a n` is A161794 at its offset 1, that is `maxPrimeGapBelow ((n+1)^2)` for `n >= 1`.
-/

namespace OMA.S_oeis_a161795

/-- The largest gap `q - p` between consecutive primes `p < q` below `N`, or `0` if there is
no pair of consecutive primes below `N`. -/
noncomputable def maxPrimeGapBelow (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).product (Finset.range N)).sup fun pq =>
    if pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧ ∀ r, pq.1 < r → r < pq.2 → ¬ r.Prime
      then pq.2 - pq.1 else 0

/-- OEIS A161794 (offset 1): the largest prime gap for primes less than `(n+1)^2`. -/
noncomputable def a (n : ℕ) : ℕ := maxPrimeGapBelow ((n + 1) ^ 2)

/-- The conjecture suggested by the data of A161794: prime gaps grow slower than the square
intervals that contain them, i.e. the largest gap below `(n+1)^2` is `o(2n+1)`. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (2 * (n : ℝ) + 1)) Filter.atTop
    (nhds 0) := by
  sorry

end OMA.S_oeis_a161795
