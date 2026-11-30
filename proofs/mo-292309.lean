import OMAStatements.S_mo_292309

open Matrix Complex

private theorem trace_adjoint_mul_self_re_nonneg {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ (Xᴴ * X).trace.re := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem trace_adjoint_mul_re_le {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Xᴴ * Y).trace.re ≤ (1 / 2) * (Xᴴ * X).trace.re + (1 / 2) * (Yᴴ * Y).trace.re := by
  have ha := trace_adjoint_mul_self_re_nonneg (X - Y)
  have hsym : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
    have h := Matrix.trace_conjTranspose (Xᴴ * Y)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    simpa [Complex.star_def] using congrArg Complex.re h
  simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.trace_sub, Complex.sub_re,
    hsym] at ha
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  have hAA := hA.eq
  have hBB := hB.eq
  constructor
  · simpa only [hAA, hBB, pow_two] using trace_adjoint_mul_re_le A B
  · let X := A * B
    have hfirst : (X ^ 2).trace.re ≤ (Xᴴ * X).trace.re := by
      have h := trace_adjoint_mul_re_le Xᴴ X
      rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm X Xᴴ] at h
      rw [pow_two]
      linarith
    have hcycle : (Xᴴ * X).trace = (A ^ 2 * B ^ 2).trace := by
      simp only [X, Matrix.conjTranspose_mul, hAA, hBB, pow_two]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm B (A * (A * B))]
      simp only [Matrix.mul_assoc]
    have hA2 : (A ^ 2)ᴴ = A ^ 2 := by simp [pow_two, hAA]
    have hB2 : (B ^ 2)ᴴ = B ^ 2 := by simp [pow_two, hBB]
    have hsecond := trace_adjoint_mul_re_le (A ^ 2) (B ^ 2)
    rw [hA2, hB2, ← pow_add, ← pow_add] at hsecond
    rw [hcycle] at hfirst
    exact hfirst.trans hsecond
