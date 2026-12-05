import OMAStatements.S_mo_202012
import Mathlib

open OMA.S_mo_202012

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (Real.log 3 / Real.log 2) * (1 + K / Real.log 2) =
      Real.log 3 * (Real.log 2 + K) / Real.log 2 ^ 2 := by
    first | (field_simp; ring1) | field_simp | ring1
  rw [e, lt_div_iff₀ (by positivity)] at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
  nlinarith
