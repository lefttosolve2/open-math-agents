import OMAStatements.S_mo_455971
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_455971.main := fun n f g =>
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
