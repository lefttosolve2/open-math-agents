import OMAStatements.S_mo_187535
import Mathlib

open OMA.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  intro X R S
  ext p
  simp [RelStar, RelComp, not_forall, not_or]
