import OMAStatements.S_mo_381258
import Mathlib

open OMA.S_mo_381258

theorem OMA.solution : type_of% @OMA.S_mo_381258.main := by
  intro α
  exact Cardinal.cantor (Cardinal.mk α)
