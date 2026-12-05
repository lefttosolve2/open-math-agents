import OMAStatements.S_mo_364876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by

  intro Ω _ _ p X t hp hX ht
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter] at hi
        nlinarith [mul_nonneg (hp i) (sub_nonneg.mpr hi.2)]
    _ ≤ ∑ i, p i * X i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hp i) (hX i))
