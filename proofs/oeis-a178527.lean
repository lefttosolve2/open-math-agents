import OMAStatements.S_oeis_a178527
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178527.main) := by
  intro h
  have h593 := h 593 (by norm_num)
  revert h593
  decide +kernel
