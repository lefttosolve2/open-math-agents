import OMAStatements.S_mo_61905
import Mathlib

open OMA.S_mo_61905

theorem OMA.solution : type_of% @OMA.S_mo_61905.main := by
  intro p hp
  subst hp
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
