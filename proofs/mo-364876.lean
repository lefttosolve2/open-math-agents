import OMAStatements.S_mo_364876

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  rw [mul_sum]
  refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · have h := mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (hp i)
    simpa only [mul_comm t] using h
  · intro i _ _
    exact mul_nonneg (hp i) (hX i)
