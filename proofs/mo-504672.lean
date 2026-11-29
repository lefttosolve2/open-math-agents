import OMAStatements.S_mo_504672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504672.main := by
  intro p hp P hP X hX hPX hPG
  exact hPG.card_modEq_card_fixedPoints X
