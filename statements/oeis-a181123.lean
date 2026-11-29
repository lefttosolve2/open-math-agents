import Mathlib

/-!
# A181123: no positive difference of two positive cubes is a cube

Source: https://oeis.org/A181123 (Numbers that are the differences of two positive cubes.)

The entry's comment: "The difference can be a square (see A038597), but Fermat's Last Theorem
prevents the difference from ever being a cube."

`main` states this claim: if `0 < y < x`, then `x³ - y³` is not the cube of a natural number.

Translation choices: the sequence lists the differences `x³ - y³` with `0 < y ≤ x`; its first term
`0 = x³ - x³` is the trivial difference (and is `0³`), so the claim concerns the positive
differences, i.e. `y < x`. Since `y < x`, the natural-number subtraction `x ^ 3 - y ^ 3` is the
true difference.
-/

namespace OMA.S_oeis_a181123

/-- A positive difference of two positive cubes is never a cube. -/
theorem main : ∀ x y : ℕ, 0 < y → y < x → ¬ ∃ c : ℕ, x ^ 3 - y ^ 3 = c ^ 3 := by
  sorry

end OMA.S_oeis_a181123
