import OMAStatements.S_mo_382452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382452.main := by
  intro p hp
  exact Complex.exists_root hp
