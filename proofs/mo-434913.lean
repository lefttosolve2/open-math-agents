import OMAStatements.S_mo_434913
import Mathlib

/-!
Proof of mo-434913. Zorn's lemma: zorn_le.
-/

open OMA.S_mo_434913

theorem OMA.solution : type_of% @OMA.S_mo_434913.main := by
  intro α _ h
  exact zorn_le h
