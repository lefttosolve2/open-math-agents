import OMAStatements.S_mo_298906
import Mathlib

/-!
Mathlib provides a `Fintype` instance on the class group of the ring of integers of a
number field; finiteness follows.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298906.main := by
  intro K _ _
  infer_instance
