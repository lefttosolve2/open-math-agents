import OMAStatements.S_mo_243022
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro H
  have key := H (ZMod 2) (fun g f => if g = 0 then 1 else f) (by decide) (by decide) 0 0 0
  revert key
  decide
