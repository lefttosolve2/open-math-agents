import Mathlib

/-!
# OEIS A227281: the least difference of an arithmetic progression of `k` primes is the primorial of `k`

Source: https://oeis.org/A227281

A227281 lists the first primes of the arithmetic progressions of five primes with common difference `30`
(`7, 11, 37, 107, …`). Comment: the minimal possible difference in an AP-k (an arithmetic progression of `k`
primes) is conjectured to be `k#`, the primorial of `k` (the product of the primes up to `k`), for all `k > 7`.

Conventions. The difference of a progression `a, a + d, …, a + (k - 1) d` is its common difference `d`, taken
positive, and the primorial of `k` is the product of the primes at most `k`. The claim is that for every `k > 7`
this primorial is the least difference for which a progression of `k` primes exists.
-/

namespace OMA.S_oeis_a227281

/-- The primorial of `k`: the product of the primes at most `k`. -/
def primorial (k : ℕ) : ℕ := ∏ p ∈ Nat.primesBelow (k + 1), p

/-- There is an arithmetic progression of `k` primes with difference `d`. -/
def HasAP (k d : ℕ) : Prop := ∃ a : ℕ, ∀ i < k, (a + i * d).Prime

theorem main : ∀ k : ℕ, 7 < k → IsLeast {d : ℕ | 0 < d ∧ HasAP k d} (primorial k) := by
  sorry

end OMA.S_oeis_a227281
