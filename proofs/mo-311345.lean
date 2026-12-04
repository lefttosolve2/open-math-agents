import OMAStatements.S_mo_311345

open OMA.S_mo_311345
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  repeat' apply And.intro
  all_goals
    norm_num [P, Finset.sum_range_succ, Nat.choose]
