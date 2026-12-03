import OMAStatements.S_mo_103888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  constructor <;> norm_num [Real.dist_eq]
