import OMAStatements.S_mo_432121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M h hp
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det M).mp h) with h | h <;> omega
