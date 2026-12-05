import OMAStatements.S_mo_424284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun n => rfl)
