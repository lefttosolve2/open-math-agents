import OMAStatements.S_wp_minimum_overlap_problem

open OMA.S_wp_minimum_overlap_problem

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  obtain ⟨A, hA⟩ : ∃ A : ↥halves, ∀ k : Fin 15, overlap A.val k ≤ 2 := by
    decide +kernel
  refine ⟨⟨A.val, A.property, hA⟩, ?_⟩
  have h : ∀ A : ↥halves, ∃ k : Fin 15, 2 ≤ overlap A.val k := by
    decide +kernel
  exact fun B hB => h ⟨B, hB⟩