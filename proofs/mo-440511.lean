import OMAStatements.S_mo_440511
import Mathlib

open OMA.S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h x hh
    have := h (x + hh) x
    simpa [Real.dist_eq] using this
  · intro h x y
    have := h y (x - y)
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, Real.dist_eq]
    exact this
