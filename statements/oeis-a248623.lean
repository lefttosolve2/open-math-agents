import Mathlib

/-!
# A248623: number of primes in the interval (k*n, (k+1)*n)

Triangle `T(n,k)`, read by rows, `n >= 1` and `1 <= k <= n`: `T(n,k)` is the number of primes in
`[k*n, (k+1)*n]` with both endpoints excluded, i.e. the number of primes `p` with
`k*n < p < (k+1)*n`.  The first column `k = 1` counts the primes in `(n, 2n)` (A060715) and the
falling diagonal `n = k` is A089610.

Conjecture (OEIS A248623, Bob Selcoe, Oct 10 2014): apart from the trivial `T(1,1) = 0`, whose
interval `(1,2)` contains no integer at all, every coefficient of the triangle is positive.  In
other words, for all `n >= k >= 1` with `n > 1` the open interval `(k*n, (k+1)*n)` contains at
least one prime.  The cases `k = 1` (Bertrand's postulate, Chebyshev), `k = 2` (El Bachraoui) and
`k = 3` (Loo) are theorems; the remaining cases, all with `k <= n`, are open.  Taking `k = n` shows
that the conjecture implies the first half of Oppermann's conjecture, that `(n^2, n^2 + n)`
contains a prime for every `n >= 2`.

The bound `k <= n` is essential to the truth of the claim, not a technicality: without it the
analogue is false, since already `k = 4`, `n = 2` gives the interval `(8,10)`, which contains no
prime (the entry records only that `k = 1, 2, 3, 5, 9, 14` work for every `n > 1`).

Source: https://oeis.org/A248623
Credit: @trnorga
-/

namespace OMA.S_oeis_a248623

/-- `T n k` is the number of primes `p` with `k*n < p < (k+1)*n`, the coefficient `T(n,k)` of
OEIS A248623 (the interval `[k*n, (k+1)*n]` with both endpoints excluded). -/
def T (n k : ℕ) : ℕ := ((Finset.Ico (k * n + 1) ((k + 1) * n)).filter Nat.Prime).card

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → 1 < n → 0 < T n k := by
  sorry

end OMA.S_oeis_a248623
