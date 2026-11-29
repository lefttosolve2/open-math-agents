import Mathlib

/-!
# A073046: minimal product pq over Goldbach partitions of 2n

Source: https://oeis.org/A073046
Credit: @gaudinfrederic

Definition (OEIS): write `2n = p + q` with `p, q` prime and the product
`p*q` minimal; then `a(n) = p*q`.

Conjecture (verbatim in the entry): "Assuming Goldbach's conjecture,
a(n) exists for all n >= 2." `main` states the conjectured conclusion:
for every `n ≥ 2` there is a Goldbach partition of `2n`, so `a(n)` is
defined. This is Goldbach's conjecture in the entry's own terms.

## Encoding

* `a(n)` exists iff `2n = p + q` for some primes `p, q`; `main` states
  that existence for `n ≥ 2` (for `n = 1`, `2 = ...` is impossible
  anyway, matching the `n ≥ 2` range).
-/

namespace OMA.S_oeis_a073046

/-- The conjecture underlying A073046: every `n ≥ 2` admits a Goldbach
partition `2n = p + q` with `p, q` prime. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a073046
