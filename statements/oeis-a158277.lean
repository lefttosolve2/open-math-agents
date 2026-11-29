import Mathlib

/-!
# Twin primes straddling a century

Source: https://oeis.org/A158277
Credit: @stoyanov-x

The source lists the lesser members of twin-prime pairs whose two primes lie
in different centuries and conjectures that the sequence is infinite.
-/

namespace OMA.S_oeis_a158277

/-- The zero-based century containing the positive year `n`: years `1`
through `100` are century zero, `101` through `200` are century one, and so
on. -/
def century (n : ℕ) : ℕ :=
  (n - 1) / 100

/-- `p` is the lesser member of a twin-prime pair straddling a century
boundary. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ century p ≠ century (p + 2)

/-- **OEIS A158277 conjecture.** Infinitely many twin-prime pairs straddle a
century boundary. -/
theorem main : Set.Infinite {p : ℕ | isTerm p} := by
  sorry

end OMA.S_oeis_a158277
