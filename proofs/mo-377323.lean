import OMAStatements.S_mo_377323
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377323.main) := by
  intro h
  have := h 8 3 (by norm_num) (by norm_num)
  norm_num [OMA.S_mo_377323.c] at this