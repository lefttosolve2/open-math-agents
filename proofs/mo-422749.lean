import OMAStatements.S_mo_422749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422749.main := by
  intro c m hc
  have h : 0 < (1 + c ^ 2) ^ m := by positivity
  exact ⟨h, lt_mul_of_one_lt_left h hc, by ring⟩
