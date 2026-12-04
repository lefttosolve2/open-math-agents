import OMAStatements.S_mo_124337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  unfold OMA.S_mo_124337.good
  refine ⟨?_, ?_⟩
  · decide +kernel
  · exact ⟨{(0, 1), (1, 0)}, by decide +kernel⟩
