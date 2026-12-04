import OMAStatements.S_mo_61595
import Mathlib

/-!
Everything here is a finite computation with explicit permutations of fourteen darts: the lengths
of the six vertex lists, and for each of the four choices of orientations the number of orbits of
the boundary walk, counted through the least dart of each orbit. The kernel evaluates it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_61595.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
