import OMAStatements.S_mo_364876

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  calc t * ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i
      = ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hp i))
    _ ≤ ∑ i, p i * X i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hp i) (hX i))
