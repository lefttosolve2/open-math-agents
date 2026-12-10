import OMAStatements.S_mo_100844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t B
  refine ⟨Matrix.det_transvection_of_ne 0 1 (by decide) t, ?_⟩
  simp only [B, OMA.S_mo_100844.skew, OMA.S_mo_100844.pf, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.transvection,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  simp
  ring
