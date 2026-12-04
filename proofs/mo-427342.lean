import OMAStatements.S_mo_427342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427342.main := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]
  norm_num
