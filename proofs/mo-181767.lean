import OMAStatements.S_mo_181767
import Mathlib

open OMA.S_mo_181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro v
    revert v
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
