import OMAStatements.S_mo_100844

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  constructor
  · exact Matrix.det_transvection_of_ne (0 : Fin 4) 1 (by decide) t
  · simp only [pf, skew, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Fin.sum_univ_four]
    simp
    ring
