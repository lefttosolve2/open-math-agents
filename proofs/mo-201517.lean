import OMAStatements.S_mo_201517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := by
  intro K _ _ f t s h0 h
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  simp only [Finset.sum_Icc_succ_top, Finset.Icc_self, Finset.sum_singleton,
    Nat.reduceAdd, Nat.one_le_ofNat] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  rw [h4, h3, h2, h1, h0]
  field_simp
  ring
