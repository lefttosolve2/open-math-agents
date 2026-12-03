import OMAStatements.S_arxiv_2104_15128

open Polynomial OMA.S_arxiv_2104_15128

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  let P := normPolynomial b T N
  have hval (x : A) : P.eval x = Algebra.norm A (T ^ 2 + x • N) := by
    rw [Algebra.norm_eq_matrix_det b]
    change (evalRingHom x) (Matrix.det (Matrix.of _)) = _
    rw [RingHom.map_det]
    congr 1
    have hs : Algebra.leftMulMatrix b (x • N) = x • Algebra.leftMulMatrix b N :=
      (Algebra.leftMulMatrix b).toLinearMap.map_smul x N
    rw [map_add, hs]
    ext i j
    simp [smul_eq_mul, add_comm] <;> ring
  have h0 : P.coeff 0 = Algebra.norm A T ^ 2 := by
    rw [coeff_zero_eq_eval_zero, hval, zero_smul, add_zero, map_pow]
  have hp := congrArg (fun f : A[X] => f.eval (-4)) (X_mul_divX_add P)
  simp only [eval_add, eval_mul, eval_X, eval_C, h0, hval] at hp
  have hm : (-4 : A) • N = -(4 * N) := by
    rw [Algebra.smul_def, map_neg, map_ofNat, neg_mul]
  rw [hm, ← sub_eq_add_neg] at hp
  change Algebra.norm A T ^ 2 - 4 * P.divX.eval (-4) = _
  linear_combination hp
