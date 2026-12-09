import OMAStatements.S_mo_220040
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h1 := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf] at h1
  simp at h1
