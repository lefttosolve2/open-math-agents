import OMAStatements.S_mo_220040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at this
  simp at this
