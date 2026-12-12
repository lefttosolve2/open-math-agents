import OMAStatements.S_mo_292309
import Mathlib

lemma trace_ctm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (M.conjTranspose * M).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (M j i).re, mul_self_nonneg (M j i).im]

lemma trace_young {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    (X * Y).trace.re ≤ (1 / 2) * (X ^ 2).trace.re + (1 / 2) * (Y ^ 2).trace.re := by
  have h := trace_ctm_nonneg (X - Y)
  rw [Matrix.conjTranspose_sub, hX.eq, hY.eq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub] at h
  simp only [Matrix.trace_sub, Complex.sub_re] at h
  rw [Matrix.trace_mul_comm Y X] at h
  rw [pow_two X, pow_two Y]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  refine ⟨trace_young A B hA hB, ?_⟩
  have rot (W X Y Z : Matrix (Fin n) (Fin n) ℂ) :
      (W * X * (Y * Z)).trace = (X * Y * (Z * W)).trace := by
    rw [Matrix.mul_assoc W, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := trace_ctm_nonneg (A * B - B * A)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq,
    hB.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at h
  simp only [Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm (A * B) (B * A),
    rot B A A B, rot B A B A] at h
  have h4 := trace_young (A ^ 2) (B ^ 2) (hA.pow 2) (hB.pow 2)
  rw [← pow_mul, ← pow_mul, show 2 * 2 = 4 from rfl, pow_two A, pow_two B] at h4
  rw [pow_two (A * B)]
  linarith
