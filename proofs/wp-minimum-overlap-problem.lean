import OMAStatements.S_wp_minimum_overlap_problem
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_minimum_overlap_problem.main := by
  unfold OMA.S_wp_minimum_overlap_problem.halves OMA.S_wp_minimum_overlap_problem.overlap
  constructor
  · exact ⟨{0,1,3,7}, by decide +kernel, by decide +kernel⟩
  · decide +kernel
