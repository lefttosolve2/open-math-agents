import OMAStatements.S_arxiv_2104_15128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  have hev : ∀ r : A, (OMA.S_arxiv_2104_15128.normPolynomial b T N).eval r =
      (r • Algebra.leftMulMatrix b N + Algebra.leftMulMatrix b (T ^ 2)).det := by
    intro r
    unfold OMA.S_arxiv_2104_15128.normPolynomial
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  have h0 : (OMA.S_arxiv_2104_15128.normPolynomial b T N).coeff 0 = Algebra.norm A T ^ 2 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hev 0, zero_smul, zero_add,
      ← Algebra.norm_eq_matrix_det, map_pow]
  have e : T ^ 2 - 4 * N = (-4 : A) • N + T ^ 2 := by
    rw [Algebra.smul_def, map_neg, map_ofNat]; ring
  have h4 : (OMA.S_arxiv_2104_15128.normPolynomial b T N).eval (-4) =
      Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev, Algebra.norm_eq_matrix_det b, e, map_add, map_smul]
  have key := congrArg (Polynomial.eval (-4 : A))
    (Polynomial.divX_mul_X_add (OMA.S_arxiv_2104_15128.normPolynomial b T N))
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h0, h4] at key
  linear_combination key
