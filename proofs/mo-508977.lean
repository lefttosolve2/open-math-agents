import OMAStatements.S_mo_508977
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508977.main := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith [h]
