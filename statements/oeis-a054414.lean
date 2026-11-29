import Mathlib

/-!
# A054414: powers of two and ternary digits

Source: https://oeis.org/A054414
Credit: @stoyanov-x

OEIS A054414 records N. J. A. Sloane's conjecture (reported there by Mohammed
Bouayoun, April 24 2006) that for every integer `n ≥ 15`, the ternary expansion
of `2^n` contains a zero.

Mathlib's `Nat.digits 3 m` is the list of ternary digits of a natural number
`m`. Because the conjecture only concerns `n ≥ 15`, the empty-digit convention
for zero and leading-zero conventions are immaterial.
-/

namespace OMA.S_oeis_a054414

/-- Sloane's ternary-zero conjecture for powers of two, as recorded in A054414. -/
theorem main : ∀ n : ℕ, 15 ≤ n → 0 ∈ Nat.digits 3 (2 ^ n) := by
  sorry

end OMA.S_oeis_a054414
