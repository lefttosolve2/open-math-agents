import Mathlib

/-!
# A227282: First primes of arithmetic progressions of 7 primes each with the common difference 210.

Source: https://oeis.org/A227282
Credit: @GodGMN

The entry states: "The minimal possible difference in an AP-k is conjectured to be k# for all
k > 7." Here an AP-k is an arithmetic progression of `k` primes `p, p + d, ..., p + (k - 1) d`
with common difference `d > 0`, and `k#` is the primorial of `k`, the product of all primes
`≤ k` (Mathlib's `primorial k`). We state: for every `k > 7`, the number `k#` is the least
positive `d` that is the common difference of some arithmetic progression of `k` primes.

The same conjecture is recorded in A227283 and is stated in the same form in
`statements/oeis-a227283.lean`.
-/

namespace OMA.S_oeis_a227282

/-- `d` is the (positive) common difference of some arithmetic progression of `k` primes. -/
def IsAPDiff (k d : ℕ) : Prop := 0 < d ∧ ∃ p : ℕ, ∀ i < k, (p + i * d).Prime

theorem main : ∀ k : ℕ, 7 < k → IsLeast {d : ℕ | IsAPDiff k d} (primorial k) := by
  sorry

end OMA.S_oeis_a227282
