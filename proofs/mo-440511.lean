import OMAStatements.S_mo_440511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hf x h
    have h1 := hf (x + h) x
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : x + h - x = h := by ring
    rw [h2] at h1
    exact h1
  · intro hf x y
    have h1 := hf y (x - y)
    have h2 : y + (x - y) = x := by ring
    rw [h2] at h1
    rw [Real.dist_eq, Real.dist_eq]
    exact h1
