import OMAStatements.S_mo_423399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hh
  rw [div_eq_iff (pow_ne_zero 2 hh)]
  ring
