import OMAStatements.S_mo_450112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  refine ⟨(-35) + (110) * Polynomial.X ^ 4 + (-405) * Polynomial.X ^ 8 + (851) * Polynomial.X ^ 12 + (-2025) * Polynomial.X ^ 16 + (2750) * Polynomial.X ^ 20 + (-4375) * Polynomial.X ^ 24 + (3125) * Polynomial.X ^ 28 + (-3125) * Polynomial.X ^ 32, ?_⟩
  unfold OMA.S_mo_450112.approximation
  ring
