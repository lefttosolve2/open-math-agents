import OMAStatements.S_mo_417374
import Mathlib

/-! Proof of mo-417374 from Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_417374.main :=
  fun a b c ha hb => not_fermat_42 ha hb
