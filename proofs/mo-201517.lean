import OMAStatements.S_mo_201517
import Mathlib.Tactic

-- Problem: sym⁴_t f as a 4×4 determinant (MathOverflow 201517)
-- Credit: @yhay81
-- Unfold the recursion for n = 1..4 and expand the determinant along the first column.

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  rw [show Finset.Icc 1 1 = {1} by rfl] at h1
  rw [show Finset.Icc 1 2 = {1, 2} by rfl] at h2
  rw [show Finset.Icc 1 3 = {1, 2, 3} by rfl] at h3
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by rfl] at h4
  simp [Finset.sum_insert, h0] at h1 h2 h3 h4
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.succ]
  rw [h4, h3, h2, h1]
  field_simp
  ring
