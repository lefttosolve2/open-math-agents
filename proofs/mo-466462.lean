import OMAStatements.S_mo_466462
import Mathlib

/-!
This is Mathlib's bound `primorial_le_four_pow` (Chebyshev's bound via central binomial coefficients).
-/

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  exact fun n => primorial_le_four_pow n
