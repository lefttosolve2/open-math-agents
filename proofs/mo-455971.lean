import OMAStatements.S_mo_455971
import Mathlib

/-!
Cauchy-Schwarz for finite sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455971.main := by
  exact fun _ f g => Finset.sum_mul_sq_le_sq_mul_sq _ f g
