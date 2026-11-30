import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  dsimp only
  set u := 1 + 2 * p with hu
  have hp' : p = (u - 1) / 2 := by rw [hu]; ring
  rw [hp']
  field_simp
  ring
