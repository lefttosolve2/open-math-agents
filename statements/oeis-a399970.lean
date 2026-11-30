import Mathlib

/-!
# A399970: Largest elements of integral Diophantine quadruples.

Source: https://oeis.org/A399970
Credit: @CrimsonSithria

The open content of the entry is the regularity conjecture stated in its comments:

"It is conjectured that any Diophantine quadruple must be regular."

A tuple `(b(1), ..., b(k))` of positive integers is an integral Diophantine `k`-tuple
when `b(i) * b(j) + 1` is a square for all `i < j`. Arkin, Hoggatt, and Straus showed
that for an integral Diophantine triple `(a, b, c)` with `r^2 = ab + 1`, `s^2 = bc + 1`,
`t^2 = ac + 1`, the extension `d+ = a + b + c + 2abc + 2rst` gives an integral
Diophantine quadruple `(a, b, c, d+)` with `d+ > max(a, b, c)`; such a quadruple is
called *regular*. The conjecture is that every integral Diophantine quadruple arises
this way, i.e. its largest element equals `a + b + c + 2abc + 2rst` for the positive
square roots of the three triple pair-products plus one.
-/

namespace OMA.S_oeis_a399970

/-- `(a, b, c, d)` is an integral Diophantine quadruple in increasing order: positive
integers with `a < b < c < d` such that the product of any two distinct terms plus one
is a perfect square. -/
def IsDiophantineQuadruple (a b c d : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (a * d + 1) ∧
    IsSquare (b * c + 1) ∧ IsSquare (b * d + 1) ∧ IsSquare (c * d + 1)

/-- The regularity conjecture on integral Diophantine quadruples: every integral
Diophantine quadruple is regular, meaning its largest element is
`a + b + c + 2abc + 2rst` where `r`, `s`, `t` are the positive square roots of
`ab + 1`, `bc + 1` and `ac + 1` respectively. -/
theorem main : ∀ a b c d : ℕ, IsDiophantineQuadruple a b c d →
    ∃ r s t : ℕ, r ^ 2 = a * b + 1 ∧ s ^ 2 = b * c + 1 ∧ t ^ 2 = a * c + 1 ∧
      d = a + b + c + 2 * a * b * c + 2 * r * s * t := by
  sorry

end OMA.S_oeis_a399970
