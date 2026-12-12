import OMAStatements.S_mo_100844

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  constructor
  · exact Matrix.det_transvection_of_ne 0 1 (by decide) t
  · simp [pf, skew, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.single_apply, Matrix.one_apply]
    <;> norm_num <;> ring