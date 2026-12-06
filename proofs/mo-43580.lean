import OMAStatements.S_mo_43580
import Mathlib.Tactic

/-!
# Proof for MO 43580 (Divisor sum of the von Mangoldt function)

Directly by `ArithmeticFunction.vonMangoldt_sum`.
-/

/-- Proves `OMA.S_mo_43580.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_43580.main := by
  intro n
  exact ArithmeticFunction.vonMangoldt_sum
