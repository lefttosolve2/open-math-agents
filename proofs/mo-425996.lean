import OMAStatements.S_mo_425996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.coe_addRight]
  rw [hχ]
  ring
