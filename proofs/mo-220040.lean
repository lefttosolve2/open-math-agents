import OMAStatements.S_mo_220040
import Mathlib

/-!
# No linear map from a plane onto a fifteen-dimensional space

The range of a linear map has dimension at most that of its domain, and `15 > 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h := f.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h
  simp at h
