import OMAStatements.S_mo_16303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  have h : (∑ i, ((k i)^2 + (k i+a i)^2)) =
      2*(∑ i, (k i+a i/2)^2) + (∑ i, (a i)^2)/2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [← Real.exp_add]
  congr 1
  rw [h]
  field_simp
  ring