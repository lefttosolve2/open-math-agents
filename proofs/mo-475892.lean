import OMAStatements.S_mo_475892
import Mathlib

/-! The Cayley–Hamilton theorem, from Mathlib's `Matrix.aeval_self_charpoly`. -/

theorem OMA.solution : type_of% @OMA.S_mo_475892.main := by
  intro n M
  exact Matrix.aeval_self_charpoly M
