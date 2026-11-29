import Mathlib

/-!
# A069136: numbers that are not the sum of 5 nonnegative cubes

Source: https://oeis.org/A069136
Credit: @gaudinfrederic

Conjectures in the entry:
1. "Sequence is conjectured to be finite."
2. Richard C. Schroeppel: "It is conjectured that 7373170279850 is the
   largest number requiring more than four cubes (see Deshouillers et
   al.)." (Deshouillers-Hennecart-Landreau, Math. Comp. 69 (2000).)

`main` states the second, stronger conjecture; it implies the first
since a sum of four nonnegative cubes is also a sum of five nonnegative
cubes.

## Encoding

* "Requiring more than four cubes" means: not a sum of four nonnegative
  cubes, i.e. `∀ a b c d : ℕ, a^3 + b^3 + c^3 + d^3 ≠ n`.
* `IsGreatest S N` means `N ∈ S` and `N` is an upper bound of `S`.
-/

namespace OMA.S_oeis_a069136

/-- Numbers that are not a sum of four nonnegative cubes. -/
def NotSum4Cubes : Set ℕ :=
  {n | ∀ a b c d : ℕ, a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ n}

/-- The Deshouillers-Hennecart-Landreau conjecture quoted in A069136:
`7373170279850` is the largest integer that is not a sum of four
nonnegative cubes. -/
theorem main : IsGreatest NotSum4Cubes 7373170279850 := by
  sorry

end OMA.S_oeis_a069136
