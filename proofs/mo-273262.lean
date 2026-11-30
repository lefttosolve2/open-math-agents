import OMAStatements.S_mo_273262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273262.main := by
  intro G _ _ p _
  first
    | exact card_sylow_modEq_one p G
    | exact card_sylow_modEq_one
