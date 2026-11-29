import OMAStatements.S_mo_173052
import Mathlib

open OMA.S_mo_173052

theorem OMA.solution : type_of% @OMA.S_mo_173052.main := by
  refine ⟨(fun θ x z => if θ then
    (if x then (if z then 1/2 else 0) else 1/4)
    else (if x then 3/8 else 1/8)), ?_⟩
  norm_num [Bool.forall_bool, Fintype.sum_bool]
