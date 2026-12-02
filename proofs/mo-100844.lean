import OMAStatements.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_transvection_of_ne]
    decide
  · simp [OMA.S_mo_100844.pf, OMA.S_mo_100844.skew, Matrix.mul_apply,
      Matrix.transvection, Matrix.single, Fin.sum_univ_four]
    ring
