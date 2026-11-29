import Mathlib

/-!
# A134546: Triangle read by rows: T(n, k) = Sum_{j=0..n} floor(j / k)

Source: https://oeis.org/A134546
Credit: @trnorga

Formalizes the OEIS A134546 conjecture (Bob Selcoe, Aug 21 2016):

  Conjecture: For T(n, k) n >= k^(3/2), there is at least one prime in the
  interval [T(n-1, k+1), T(n, k)].

Conventions:
* `T n k = sum_{j=0}^{n} floor (j / k)`, exactly as in the OEIS name and in the
  entry program `t(n,k) = if (k>n, 0, if (n==1, 1, t(n-1,k) + n\k))`, which is the
  same recurrence: `T n k = T (n-1) k + n / k` for `n >= 2`. Note that the sum runs
  over `j = 0, 1, ..., n`, i.e. `n + 1` terms, so that `T 1 1 = 1` and
  `T n 1 = n * (n + 1) / 2` (A000217). For `k = 0` natural division is used, and the
  statement below only quantifies over `k >= 1`.
* The hypothesis `n >= k^(3/2)` is stated as `k ^ 3 <= n ^ 2`; both sides are
  nonnegative, so this is the same condition in the natural numbers.
* The interval `[T(n-1, k+1), T(n, k)]` is the closed integer interval, and primality
  is Mathlib's `Nat.Prime`.
* The triangle is indexed from `n = 1`, and the left endpoint is the entry `T(n-1, k+1)`
  of row `n - 1`, which is a row of the triangle only when `n >= 2`. Hence the claim is
  stated for `2 <= n`. This restriction is not cosmetic: at `n = k = 1` the interval is
  `[T 0 2, T 1 1] = [0, 1]`, which contains no prime.

The entry also records the (separate, proved) result of Daniel Hoying that `T(n, k)` is
composite for `n >= 3 * k`; that is not part of the conjecture stated here.
-/

namespace OMA.S_oeis_a134546

/-- The triangle entry `T(n, k) = sum_{j=0}^{n} floor(j / k)`. -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), j / k

/-- For `k >= 1` and `n >= k^(3/2)` (i.e. `k^3 <= n^2`), the interval
`[T(n-1, k+1), T(n, k)]` contains at least one prime. -/
theorem main :
    ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ^ 3 ≤ n ^ 2 →
      ∃ p : ℕ, T (n - 1) (k + 1) ≤ p ∧ p ≤ T n k ∧ Nat.Prime p := by
  sorry

end OMA.S_oeis_a134546
