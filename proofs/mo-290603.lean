import OMAStatements.S_mo_290603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290603.main := by
  rw [card_derangements_fin_eq_numDerangements]
  first
    | decide
    | rfl
