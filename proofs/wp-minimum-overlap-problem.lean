import OMAStatements.S_wp_minimum_overlap_problem

open OMA.S_wp_minimum_overlap_problem in
theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  refine ⟨⟨{0, 1, 3, 7}, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
