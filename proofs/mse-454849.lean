import OMAStatements.S_mse_454849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_454849.main := by
  intro x hx
  have h : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring
