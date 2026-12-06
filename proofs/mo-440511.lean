import OMAStatements.S_mo_440511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro H x h
    have := H (x+h) x
    simpa [Real.dist_eq] using this
  · intro H x y
    have := H y (x - y)
    simpa [Real.dist_eq] using this
