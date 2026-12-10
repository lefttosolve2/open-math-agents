import OMAStatements.S_mo_311345

open OMA.S_mo_311345
open Polynomial in

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  norm_num [P, Finset.sum_range_succ, Nat.choose]
