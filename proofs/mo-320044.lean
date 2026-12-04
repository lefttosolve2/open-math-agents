import OMAStatements.S_mo_320044
import Mathlib

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  constructor
  · rw [integral_id]
    ring
    by_contra h_c; push_neg at h_c
    grind
  · rw [integral_pow]
    norm_num
    ring
    by_contra h_c; push_neg at h_c
    grind
