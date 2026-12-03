import OMAStatements.S_mo_103888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  simp only [Real.dist_eq]
  norm_num [abs_of_nonneg, abs_of_nonpos]
