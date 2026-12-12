import OMAStatements.S_mse_385582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_385582.main := by
  intro A hs hc hsc
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  generalize Real.sin A = s at *
  generalize Real.cos A = c at *
  have h1 : c - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsc)
  have h2 : s - c ≠ 0 := sub_ne_zero.mpr hsc
  have e1 : 1 - s / c = (c - s) / c := by rw [sub_div, div_self hc]
  have e2 : 1 - c / s = (s - c) / s := by rw [sub_div, div_self hs]
  rw [e1, e2]
  field_simp
  ring
