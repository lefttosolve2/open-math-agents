import OMAStatements.S_mo_161824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A h hn
  simpa using h.four_dvd_card (by simpa using hn)
