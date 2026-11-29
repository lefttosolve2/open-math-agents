import OMAStatements.S_mo_292309

-- Credit: @Oceanswave
/-! Direct proof of `mo-292309`: Hermitian trace bounds for `AB` and `(AB)^2`. -/

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  have hpos : ∀ M : Matrix (Fin n) (Fin n) ℂ, 0 ≤ (Mᴴ * M).trace.re := fun M => by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have h1 : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian → Y.IsHermitian →
      (X * Y).trace.re ≤ (1 / 2) * (X ^ 2).trace.re + (1 / 2) * (Y ^ 2).trace.re := fun X Y hX hY => by
    have h := hpos (X - Y)
    rw [Matrix.conjTranspose_sub, hX, hY,
      show (X - Y) * (X - Y) = X ^ 2 - X * Y - Y * X + Y ^ 2 by noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Y X] at h
    simp only [Complex.add_re, Complex.sub_re] at h; linarith
  refine ⟨h1 A B hA hB, ?_⟩
  have hAB2 := h1 (A ^ 2) (B ^ 2) (by rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hA])
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hB])
  rw [show (A ^ 2) ^ 2 = A ^ 4 by noncomm_ring, show (B ^ 2) ^ 2 = B ^ 4 by noncomm_ring] at hAB2
  have hcomm := hpos (A * B - B * A)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB,
    show (B * A - A * B) * (A * B - B * A) =
      B * (A ^ 2 * B) - (B * A) * (B * A) - (A * B) ^ 2 + A * (B ^ 2 * A) by noncomm_ring,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm B (A ^ 2 * B), show A ^ 2 * B * B = A ^ 2 * B ^ 2 by noncomm_ring,
    Matrix.trace_mul_comm A (B ^ 2 * A), show B ^ 2 * A * A = B ^ 2 * A ^ 2 by noncomm_ring,
    Matrix.trace_mul_comm (B ^ 2) (A ^ 2),
    show (B * A) * (B * A) = B * (A * B * A) by noncomm_ring,
    Matrix.trace_mul_comm B (A * B * A), show A * B * A * B = (A * B) ^ 2 by noncomm_ring] at hcomm
  simp only [Complex.add_re, Complex.sub_re] at hcomm; linarith
