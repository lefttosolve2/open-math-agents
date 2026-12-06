import OMAStatements.S_mo_426245
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [OMA.S_mo_426245.Distinct3]
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;> decide
