import OMAStatements.S_mo_201517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 hs
  have h1 := hs 1 (by norm_num)
  have h2 := hs 2 (by norm_num)
  have h3 := hs 3 (by norm_num)
  have h4 := hs 4 (by norm_num)
  rw [show Finset.Icc 1 1 = {1} by rfl] at h1
  rw [show Finset.Icc 1 2 = {1, 2} by rfl] at h2
  rw [show Finset.Icc 1 3 = {1, 2, 3} by rfl] at h3
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by rfl] at h4
  simp [Finset.sum_insert, h0] at h1 h2 h3 h4
  rw [h4, h3, h2, h1]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove, Fin.lt_def]
  field_simp
  ring
