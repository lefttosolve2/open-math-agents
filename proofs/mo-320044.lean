import OMAStatements.S_mo_320044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hpi := Real.pi_pos
  constructor
  · rw [integral_id]
    field_simp
    ring
  · rw [integral_pow]
    norm_num
    field_simp
    ring
