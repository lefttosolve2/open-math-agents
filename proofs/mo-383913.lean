import OMAStatements.S_mo_383913
import Mathlib
open OMA.S_mo_383913
theorem OMA.solution : type_of% @OMA.S_mo_383913.main := by
  classical
  intro n m t a b
  have e : inventory n m t = ∑ u : EdgeSlots n m, ∑ v : TriangleSlots n t, AddMonoidAlgebra.single (tally u v) 1 := by
    simp only [inventory, Fintype.sum_pow, Finset.sum_mul_sum, tally, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]; simp
  have T (score) : coeffTotal m t a b score = slotTotal m t a b score := by
    simp [coeffTotal, e, slotTotal, ← Finsupp.sum_finsetSum_index, add_mul]
  refine ⟨fun flag g => ?_, T, fun i _ => by rw [T, T]⟩
  simp [graphs, e, Finsupp.single_apply]
