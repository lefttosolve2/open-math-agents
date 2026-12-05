import OMAStatements.S_mo_91850
import Mathlib

/-!
A finite computation: the generator predicate quantifies over Fin 7 and Fin 6, so the kernel
evaluates the three filters (only 3 and 5 are primitive roots modulo 7).
-/

theorem OMA.solution : type_of% @OMA.S_mo_91850.main := by
  intro generator
  decide +kernel
