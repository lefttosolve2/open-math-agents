import OMAStatements.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS hST
  have htr : S.trace = 0 := by
    rw [hST, Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]
    norm_num [OMA.S_mo_346962.T, Matrix.trace]
  have hdet : S.det = 1 := by
    rw [hST, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQP,
      Matrix.det_one, one_mul]
    norm_num [OMA.S_mo_346962.T, Matrix.det_fin_two]
  have hsym : S 1 0 = S 0 1 := by
    have := congrFun (congrFun hS 0) 1
    simpa using this
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
  simp only [Matrix.det_fin_two] at hdet
  have h1 : S 1 1 = -S 0 0 := by linarith
  rw [h1, hsym] at hdet
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
