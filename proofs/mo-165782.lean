import OMAStatements.S_mo_165782
import Mathlib

open OMA.S_mo_165782

theorem OMA.solution : type_of% @OMA.S_mo_165782.main := by
  intro P L _ _ _ _ line h3 H
  unfold IsHyperplane
  apply forall_congr'
  intro l
  obtain ⟨x, y, z, hxy, hxz, hyz, ht⟩ := Finset.card_eq_three.mp (h3 l)
  rw [ht]
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> by_cases hz : z ∈ H <;>
    simp [hx, hy, hz, hxy, hxz, hyz, Finset.sum_insert, Finset.insert_inter_of_mem,
      Finset.insert_inter_of_notMem, Finset.singleton_inter_of_mem,
      Finset.singleton_inter_of_notMem, Finset.insert_subset_iff] <;> decide
