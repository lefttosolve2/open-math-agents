import OMAStatements.S_oeis_a221834
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := h 8 (by norm_num)
  revert h8
  decide +kernel
