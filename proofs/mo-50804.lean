import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  dsimp
  generalize hd : 1 + 2 * p = d at *
  field_simp [hp]
  subst d
  ring
