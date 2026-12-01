import OMAStatements.S_mo_141322
import Mathlib

open Matrix OMA.S_mo_141322

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [M, w, Matrix.scalar_apply, Matrix.sub_apply]
    ring
  · rw [Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, M, w, Matrix.scalar_apply, Matrix.sub_apply,
      Fin.sum_univ_succ, Fin.succAbove]
    ring
