import OMAStatements.S_mo_344378

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 344378

Lagrange's four-square theorem states that every natural number can be written as a sum of four
squares of natural numbers. This is directly proved in Mathlib as `Nat.sum_four_squares`,
via Euler's four-square identity and the prime case.
-/

/-- Every natural number is a sum of four squares of natural numbers. -/
theorem OMA.solution : type_of% @OMA.S_mo_344378.main := by
  intro n
  exact Nat.sum_four_squares n
