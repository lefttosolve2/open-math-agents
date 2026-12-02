import OMAStatements.S_mo_467642
import Mathlib

open OMA.S_mo_467642 

theorem OMA.solution : type_of% @OMA.S_mo_467642.main := by
  constructor
  · norm_num [Finset.sum_insert]
  · decide
