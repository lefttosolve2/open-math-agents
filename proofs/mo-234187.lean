import OMAStatements.S_mo_234187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := by
  constructor
  · intro a b c d h
    have hsq1 : 0 ≤ (a - d)^2 := sq_nonneg (a - d)
    have hsq2 : 0 ≤ (b + c)^2 := sq_nonneg (b + c)
    nlinarith
  · norm_num
