import OMAStatements.S_oeis_a175425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a175425.main := by
  intro n
  unfold OMA.S_oeis_a175425.a
  split_ifs <;> omega
