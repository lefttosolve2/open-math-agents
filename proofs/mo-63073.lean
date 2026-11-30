import OMAStatements.S_mo_63073
import Mathlib

open OMA.S_mo_63073 in
theorem OMA.solution : type_of% @OMA.S_mo_63073.main := by
  intro n P Q h
  unfold value
  refine iSup_mono fun x => iInf_mono fun y => ?_
  exact EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i j) (x.2.1 i)) (y.2.1 j))
