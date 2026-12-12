import OMAStatements.S_mo_250671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4, zero_mul, zero_mul, sub_zero]
  generalize (b : ZMod 4) = x
  fin_cases x <;> decide
