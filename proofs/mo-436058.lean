import OMAStatements.S_mo_436058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436058.main := by
  intro n f S C hf ha hS he hC hSC
  refine ⟨C, ?_, ?_, ?_⟩
  · exact hC
  · intro x
    exact C.subtypeL.analyticAt x
  · grind
