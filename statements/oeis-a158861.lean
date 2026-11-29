import Mathlib

/-!
# Twin primes straddling a millennium

Source: https://oeis.org/A158861
Credit: @stoyanov-x

The source lists the lesser members of twin-prime pairs whose two primes lie
in different millennia and conjectures that the sequence is infinite.
-/

namespace OMA.S_oeis_a158861

/-- The zero-based millennium containing the positive year `n`: years `1`
through `1000` are millennium zero, `1001` through `2000` are millennium one,
and so on. -/
def millennium (n : ℕ) : ℕ :=
  (n - 1) / 1000

/-- `p` is the lesser member of a twin-prime pair straddling a millennium
boundary. -/
def isTerm (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ millennium p ≠ millennium (p + 2)

/-- **OEIS A158861 conjecture.** Infinitely many twin-prime pairs straddle a
millennium boundary. -/
theorem main : Set.Infinite {p : ℕ | isTerm p} := by
  sorry

end OMA.S_oeis_a158861
