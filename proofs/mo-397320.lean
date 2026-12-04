import OMAStatements.S_mo_397320
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  classical
  exact hG.card_edgeFinset
