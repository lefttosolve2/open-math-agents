import OMAStatements.S_mo_233344

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ hn
  let A := M + diagonal d
  let N := M * A⁻¹
  change N.trace = (det (A.map C + (X : ℝ[X]) • M.map C)).coeff 1 / A.det
  have hN : N * A = M := Matrix.nonsing_inv_mul_cancel_right A M (isUnit_iff_ne_zero.mpr hn)
  have hfactor :
      A.map C + (X : ℝ[X]) • M.map C = (1 + (X : ℝ[X]) • N.map C) * A.map C := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.map_mul (f := C), hN]
  have hdet : (A.map C).det = C A.det := ((C : ℝ →+* ℝ[X]).map_det A).symm
  rw [hfactor, Matrix.det_mul, hdet, Polynomial.coeff_mul_C, Matrix.coeff_det_one_add_X_smul_one]
  exact (mul_div_cancel_right₀ _ hn).symm
