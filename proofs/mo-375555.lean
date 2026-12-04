import OMAStatements.S_mo_375555
open OMA.S_mo_375555
open scoped BigOperators

lemma gram_det_nonneg_375555 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (A.transpose * A).det := by
  have h : (A.conjTranspose * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.det_nonneg

lemma gram_det_zero_375555 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (h : m < n) :
    (A.transpose * A).det = 0 := by
  let e : Fin n ≃ Fin m ⊕ Fin (n - m) :=
    (finCongr (show n = m + (n - m) by omega)).trans finSumFinEquiv.symm
  let C : (Fin m ⊕ Fin (n - m)) → Fin n → ℝ :=
    fun i j => Sum.elim (fun k => A k j) (fun _ => 0) i
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => C (e i) j
  have hGram : B.transpose * B = A.transpose * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc
      ∑ k : Fin n, B k i * B k j =
          ∑ k : Fin m ⊕ Fin (n - m), C k i * C k j :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ k : Fin m, A k i * A k j := by
        simp [Fintype.sum_sum_type, C]
  let r : Fin n := e.symm (Sum.inr ⟨0, by omega⟩)
  have hr (j : Fin n) : B r j = 0 := by simp [B, r, C]
  have hB : B.det = 0 := by
    exact?
  rw [← hGram, Matrix.det_mul, hB, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_375555.main := by
  refine ⟨?_, gram_det_nonneg_375555, ?_, gram_det_zero_375555, ?_, ?_, ?_⟩
  · intro m n A
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    <;> simp only [pow_two]
  · intro n A
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
  · intro m n A Q hQ
    have hprod : (A * Q).transpose * (A * Q) = Q.transpose * (A.transpose * A) * Q := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hprod]
    constructor
    · rw [Matrix.trace_mul_comm, ← mul_assoc, hQ, one_mul]
    · have hdet := congrArg Matrix.det hQ
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rw [mul_comm Q.det (A.transpose * A).det, mul_assoc, hdet, mul_one]
  · intro X _ μ m n A
    exact MeasureTheory.integral_nonneg (fun x => gram_det_nonneg_375555 m n (A x))
  · intro X _ μ m n A h
    simp [gram_det_zero_375555 m n _ h]
