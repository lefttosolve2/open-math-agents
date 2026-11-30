import OMAStatements.S_mo_191457
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191457.main := by
  refine ⟨by ring, ?_, fun q => by nlinarith [sq_nonneg (q - 1 / 2)]⟩
  rw [coeff_add, coeff_sub, coeff_one, coeff_X_one, coeff_X_pow]
  norm_num
