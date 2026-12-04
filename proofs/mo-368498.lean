import OMAStatements.S_mo_368498
import Mathlib

open OMA.S_mo_368498 in
-- Rows 3,4,5 give the 3x3 submatrix with rows (1,1,0),(1,0,1),(0,1,1) of determinant -2.
theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  constructor
  · decide +kernel
  · intro h
    have h3 := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
    have hd : (inc.submatrix ![3, 4, 5] ![0, 1, 2]).det = -2 := by
      rw [Matrix.det_fin_three]
      decide +kernel
    rw [hd] at h3
    obtain ⟨s, hs⟩ := h3
    cases s <;> simp at hs
