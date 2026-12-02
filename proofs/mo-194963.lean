import OMAStatements.S_mo_194963
import Mathlib

/-! Finite computation over all permutations of the three groups, checked by the kernel. -/

open OMA.S_mo_194963

theorem OMA.solution : type_of% @OMA.S_mo_194963.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cuts; decide +kernel
  · unfold cuts; decide +kernel
  · unfold cuts; decide +kernel
