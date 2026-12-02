import OMAStatements.S_mo_233344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ hdet
  set A := M + Matrix.diagonal d with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have key : A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C =
      A.map Polynomial.C * (1 + (Polynomial.X : Polynomial ℝ) • (A⁻¹ * M).map Polynomial.C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hC : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det (Polynomial.C : ℝ →+* Polynomial ℝ) A).symm
  rw [key, Matrix.det_mul, hC, Polynomial.coeff_C_mul,
    Matrix.coeff_det_one_add_X_smul_one, Matrix.trace_mul_comm A⁻¹ M]
  field_simp
