import OMAStatements.S_mo_237449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  let t : LaurentPolynomial ℂ := LaurentPolynomial.T 1
  have ht : IsUnit (e.symm t) := (LaurentPolynomial.isUnit_T 1).map e.symm
  obtain ⟨a, ha, he⟩ := Polynomial.isUnit_iff.mp ht
  have hh := congrArg e he
  change e (algebraMap ℂ (Polynomial ℂ) a) = e (e.symm t) at hh
  rw [e.commutes, e.apply_symm_apply, ← LaurentPolynomial.C_eq_algebraMap] at hh
  have hcoeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) hh
  change (AddMonoidAlgebra.single (0 : ℤ) a).coeff 1 =
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)).coeff 1 at hcoeff
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0)] at hcoeff
  exact zero_ne_one hcoeff
