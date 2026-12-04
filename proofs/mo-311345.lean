import OMAStatements.S_mo_311345
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  norm_num [OMA.S_mo_311345.P, Finset.sum_range_succ, Nat.choose]
