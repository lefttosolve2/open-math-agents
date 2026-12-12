import OMAStatements.S_mo_275054
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275054.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨addOrderOf_zero, ZMod.addOrderOf_one n, fun x => ?_⟩
  exact addOrderOf_dvd_of_nsmul_eq_zero (by simp)
