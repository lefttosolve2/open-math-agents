import OMAStatements.S_mo_379712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  have hf : OMA.S_mo_379712.f b c k α z =
      Polynomial.C (α - 3) * Polynomial.X ^ 3 + Polynomial.C (α * b + 3 * z - 2 * b) * Polynomial.X ^ 2
      + Polynomial.C (α * c + 2 * b * z - c) * Polynomial.X + Polynomial.C (α * k + c * z) := by
    simp only [OMA.S_mo_379712.f, OMA.S_mo_379712.P, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hdeg : (OMA.S_mo_379712.f b c k α z).degree = 3 := by
    rw [hf]
    apply Polynomial.degree_cubic
    exact sub_ne_zero.mpr hα
  rw [Polynomial.discr_of_degree_eq_three hdeg, hf]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp only [OMA.S_mo_379712.R]
  norm_num
  ring
