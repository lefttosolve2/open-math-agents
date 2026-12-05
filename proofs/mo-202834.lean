import OMAStatements.S_mo_202834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  rw [show w - z = -(z - w) by ring, map_neg]
  ring
