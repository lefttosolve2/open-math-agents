import OMAStatements.S_mo_472517
import Mathlib

/-!
A finite computation on the six positive roots of A3: for the weak reading the counts are 2 and 1,
for the strict reading they are 2 and 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472517.main := by
  intro strict
  cases strict <;> decide +kernel
