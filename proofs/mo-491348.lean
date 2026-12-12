import OMAStatements.S_mo_491348
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_491348.main := by
  intro C _ _ X Y f
  exact mono_iff_isIso_fst (limit.isLimit _)
