import OMAStatements.S_oeis_a142240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a142240.main := by
  intro n _
  unfold OMA.S_oeis_a142240.a
  split_ifs <;> omega
