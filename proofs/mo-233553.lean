import OMAStatements.S_mo_233553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233553.main := by
  unfold OMA.S_mo_233553.weight OMA.S_mo_233553.gen
  refine ⟨?_, ?_⟩
  · decide +kernel
  · exact ⟨![1,1,0,0,0], by decide +kernel⟩
