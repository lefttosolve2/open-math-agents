import OMAStatements.S_mo_321210
import Mathlib

/-!
AB and BA have the same characteristic polynomial for square matrices over a commutative ring:
this is `Matrix.charpoly_mul_comm` in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  exact Matrix.charpoly_mul_comm A B
