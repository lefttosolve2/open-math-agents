import OMAStatements.S_mo_321864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · decide +kernel
  · decide +kernel
