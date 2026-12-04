import OMAStatements.S_mo_100844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  refine ⟨Matrix.det_transvection_of_ne 0 1 (by decide) t, ?_⟩
  simp only [OMA.S_mo_100844.pf, OMA.S_mo_100844.skew, Matrix.transvection, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  simp
  ring
