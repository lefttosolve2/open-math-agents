import OMAStatements.S_mo_321210
import Mathlib

/-!
# Proof of MO 321210: `charpoly (A * B) = charpoly (B * A)`

Direct application of `Matrix.charpoly_mul_comm`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  exact Matrix.charpoly_mul_comm A B
