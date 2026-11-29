import OMAStatements.S_mo_233344

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ h
  let B := M + diagonal d
  let N := M * B⁻¹
  have hB : B.det ≠ 0 := h
  have hNB : N * B = M := nonsing_inv_mul_cancel_right B M (isUnit_iff_ne_zero.mpr hB)
  have hfac : B.map C + (X : ℝ[X]) • M.map C =
      (1 + (X : ℝ[X]) • N.map C) * B.map C := by
    rw [add_mul, one_mul, smul_mul_assoc, ← Matrix.map_mul (f := C), hNB]
  change N.trace = (det (B.map C + (X : ℝ[X]) • M.map C)).coeff 1 / B.det
  have hp (p : ℝ[X]) : p.derivative.eval 0 = p.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have hdet : (B.map C).det = C B.det := (RingHom.map_det C B).symm
  rw [hfac, ← hp, det_mul, hdet, derivative_mul, derivative_C,
    mul_zero, add_zero, eval_mul, eval_C, derivative_det_one_add_X_smul, mul_div_cancel_right₀ _ hB]
