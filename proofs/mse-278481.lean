import OMAStatements.S_mse_278481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_278481.main := by
  intro x hx
  have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring
