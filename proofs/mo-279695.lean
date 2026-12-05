import OMAStatements.S_mo_279695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q hr hd
  dsimp
  field_simp
  ring
