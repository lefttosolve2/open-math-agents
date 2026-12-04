import OMAStatements.S_arxiv_2104_15128
import Mathlib

open Polynomial OMA.S_arxiv_2104_15128

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  set p := normPolynomial b T N with hp
  have hsplit : p.eval (-4) = -4 * p.divX.eval (-4) + p.eval 0 := by
    have h := X_mul_divX_add p
    have := congrArg (Polynomial.eval (-4 : A)) h
    simp only [eval_add, eval_mul, eval_X, eval_C] at this
    rw [← coeff_zero_eq_eval_zero]
    linear_combination -this
  have hev : ∀ a : A, p.eval a =
      (Matrix.of fun i j => a * Algebra.leftMulMatrix b N i j + Algebra.leftMulMatrix b (T ^ 2) i j).det := by
    intro a
    rw [hp, normPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
    ring
  have h0 : p.eval 0 = Algebra.norm A T ^ 2 := by
    rw [hev, Algebra.norm_eq_matrix_det b T, ← Matrix.det_pow, ← map_pow]
    congr 1
    ext i j
    simp
  have h4 : p.eval (-4) = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    simp only [Matrix.of_apply, map_sub, map_mul, Matrix.sub_apply]
    have h4' : Algebra.leftMulMatrix b (4 : B) = (4 : A) • (1 : Matrix ι ι A) := by
      rw [show (4 : B) = algebraMap A B 4 by rw [map_ofNat], AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      ext k l
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [h4', Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← h0, ← h4, hsplit]
  ring
