import OMAStatements.S_mo_456404
import Mathlib

open OMA.S_mo_456404

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  simp [pairing, reflect]
  ring