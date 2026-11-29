import Mathlib

/-!
# A324643: a bitwise divisor-sum sequence

Source: https://oeis.org/A324643
Credit: @stoyanov-x

OEIS A324643 consists of the natural numbers `k` satisfying

`bitand(2*k, sigma(k)) / 2 = k = bitand(k, sigma(k) - k)`,

where `bitand` is bitwise AND and `sigma(k)` is the sum of the positive
divisors of `k`.  The entry conjectures that this sequence has no odd terms,
equivalently that every term is even.

The bitwise AND is Mathlib's `&&&` on natural numbers.
-/

namespace OMA.S_oeis_a324643

/-- The sum of the positive divisors of `n`. -/
noncomputable def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors n, d

/-- The defining bitwise conditions for OEIS A324643. -/
def inA324643 (k : ℕ) : Prop :=
  ((2 * k) &&& sigma k) / 2 = k ∧ k = (k &&& (sigma k - k))

/-- The conjecture recorded in OEIS A324643. -/
theorem main : ∀ k : ℕ, inA324643 k → Even k := by
  sorry

end OMA.S_oeis_a324643
