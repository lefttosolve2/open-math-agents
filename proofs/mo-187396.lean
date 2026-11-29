import OMAStatements.S_mo_187396

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_187396.main := by
  intro n _
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · have hz : ∑ i ∈ range (n + 1), (0 : ℝ) ^ i = 1 := by
      rw [sum_eq_single 0]
      · simp
      · intro i _ hi
        exact zero_pow hi
      · simp
    have hdenom : (n : ℝ) + 2 ≠ 0 := by positivity
    simp [hz]
    field_simp
    ring
  · intro p
    norm_num [sum_range_succ]
    ring
