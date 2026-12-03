import OMAStatements.S_mo_275026
import Mathlib

open OMA.S_mo_275026


theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  constructor
  · intro u h0 h1
    rw [integral_id]
    nlinarith [sq_nonneg (u - 1/3)]
  · rw [integral_id]; norm_num
