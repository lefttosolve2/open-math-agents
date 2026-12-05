import OMAStatements.S_mo_423399
import Mathlib

/-!
(x+h)^4 - 2x^4 + (x-h)^4 = 12x^2h^2 + 2h^4; clear the denominator h^2 and expand.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hh
  rw [div_eq_iff (pow_ne_zero 2 hh)]
  ring
