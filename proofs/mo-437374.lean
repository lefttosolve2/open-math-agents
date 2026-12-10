import OMAStatements.S_mo_437374
import Mathlib

theorem P437374.d3 (i : Fin 3) : MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := by
  rw [← map_ofNat MvPolynomial.C 3]; exact MvPolynomial.pderiv_C

theorem P437374.d2 (i : Fin 3) : MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2]; exact MvPolynomial.pderiv_C

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a x y z p
  simp only [p, x, y, z, Fin.sum_univ_three]
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, P437374.d3,
    P437374.d2, nsmul_eq_mul]
  ring
