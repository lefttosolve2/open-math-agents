import OMAStatements.S_mo_234187
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := by

  refine ⟨?_, by norm_num⟩
  intro a b c d h
  nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
