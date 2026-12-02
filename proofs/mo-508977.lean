import OMAStatements.S_mo_508977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508977.main := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h]
