import OMAStatements.S_mo_430023
import Mathlib

open OMA.S_mo_430023

set_option maxRecDepth 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_430023.main := by
  unfold Possible
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
