import OMAStatements.S_mo_425996
import Mathlib

open OMA.S_mo_425996 in
theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun j => χ j * f j), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Equiv.coe_addRight]
  rw [hχ]
  ring
