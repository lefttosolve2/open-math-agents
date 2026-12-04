import OMAStatements.S_mo_364876
import Mathlib

open OMA.S_mo_364876


theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  calc t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i)
      = ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        nlinarith [hp i, hi.2]
    _ ≤ ∑ i, p i * X i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (hp i) (hX i))
