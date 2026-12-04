import OMAStatements.S_mo_181767
import Mathlib

open OMA.S_mo_181767 in
-- A finite check over the 16 vertices of the Clebsch graph.
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
  · intro v w
    revert v w
    decide +kernel
