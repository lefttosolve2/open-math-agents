import OMAStatements.S_mo_412556
import Mathlib

open OMA.S_mo_412556

theorem OMA.solution : type_of% @OMA.S_mo_412556.main := by
  intro n A x y
  have h : (∑ i, ∑ j, y i * A j i * x j) = ∑ i, ∑ j, x i * A i j * y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]; ring
