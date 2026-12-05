import OMAStatements.S_mo_447673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  rw [mul_eq_zero, Real.sqrt_eq_zero (sub_nonneg.mpr hax), sub_eq_zero]
  simp [hk]
