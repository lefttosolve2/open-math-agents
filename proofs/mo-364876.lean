import OMAStatements.S_mo_364876
import Mathlib

open BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  calc
    t * (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i) =
        ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i := by
          rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hp i) 
    _ ≤ ∑ i, p i * X i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_univ i
      · intro i hi hnot
        exact mul_nonneg (hp i) (hX i)
