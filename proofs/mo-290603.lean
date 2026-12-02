import OMAStatements.S_mo_290603
import Mathlib

/-!
card of derangements equals numDerangements 5 = 44.
-/

theorem OMA.solution : type_of% @OMA.S_mo_290603.main := by
  rw [card_derangements_fin_eq_numDerangements]; decide
