import Mathlib

/-!
# A052276: nonnegative numbers of the form `n^3 plus or minus 3`

Source: https://oeis.org/A052276
Credit: @stoyanov-x

The source conjectures that this sequence has infinitely many terms in common with
A003325, the numbers that are the sum of two positive cubes:

`It is conjectured that A003325 and A052276 (the current sequence) have infinitely
many numbers in common, although only one example (128) is known.`

The expression `n^3 - 3` is represented as `m + 3 = n^3`, so no truncated natural
number subtraction enters the definition.  Both prime cubes in A003325 are positive.
-/

namespace OMA.S_oeis_a052276

/-- The positive-cube condition defining A003325. -/
def IsSumOfTwoPositiveCubes (m : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m = a ^ 3 + b ^ 3

/-- The nonnegative terms `n^3 + 3` and `n^3 - 3`, defining A052276. -/
def IsCubePlusOrMinusThree (m : ℕ) : Prop :=
  ∃ n : ℕ, m = n ^ 3 + 3 ∨ m + 3 = n ^ 3

theorem main :
    ({m : ℕ | IsSumOfTwoPositiveCubes m ∧ IsCubePlusOrMinusThree m} : Set ℕ).Infinite := by
  sorry

end OMA.S_oeis_a052276
