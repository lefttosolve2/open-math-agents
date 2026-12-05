import OMAStatements.S_arxiv_2104_15128

open Polynomial OMA.S_arxiv_2104_15128

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  have evalNorm (x : A) :
      (normPolynomial b T N).eval x = Algebra.norm A (x • N + T ^ 2) := by
    rw [Algebra.norm_eq_matrix_det b]
    change (evalRingHom x) (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C, map_add, map_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h := congrArg (fun p : A[X] => p.eval (-4)) (X_mul_divX_add (normPolynomial b T N))
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at h
  rw [evalNorm 0, zero_smul, zero_add, map_pow, evalNorm (-4)] at h
  rw [show (-4 : A) • N + T ^ 2 = T ^ 2 - 4 * N by
    rw [Algebra.smul_def, map_neg, map_ofNat, neg_mul]
    ring] at h
  rw [← h]
  ring
