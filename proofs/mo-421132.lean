import OMAStatements.S_mo_421132
import Mathlib

/-!
This is the norm-preserving Hahn-Banach extension theorem, available in Mathlib for real and
complex normed spaces.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
