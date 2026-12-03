import OMAStatements.S_mo_237449

namespace OMA.P_mo_237449

open OMA.S_mo_237449

theorem solution : ¬ Nonempty (Polynomial ℂ ≃ₐ[ℂ] LaurentPolynomial ℂ) := by
  rintro ⟨e⟩
  have hT_unit : IsUnit (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) :=
    ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩, rfl⟩
  have hp_unit : IsUnit (e.symm (LaurentPolynomial.T 1)) :=
    hT_unit.map e.symm.toRingHom
  obtain ⟨c, hc_ne, hp_eq⟩ := Polynomial.isUnit_iff.mp hp_unit
  have heq : LaurentPolynomial.T (1 : ℤ) = (LaurentPolynomial.C c : LaurentPolynomial ℂ) := by
    have h1 := congr_arg e hp_eq
    rw [e.apply_symm_apply] at h1
    rw [← h1]
    have hC : Polynomial.C c = algebraMap ℂ (Polynomial ℂ) c := rfl
    rw [hC, AlgEquiv.commutes]
    rfl
  have hcoeff := congr_arg (fun f : LaurentPolynomial ℂ => f.coeff 1) heq
  have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ).coeff 1 = 1 := by
    change (Finsupp.single (1 : ℤ) (1 : ℂ)) 1 = 1
    simp
  have h0 : (LaurentPolynomial.C c : LaurentPolynomial ℂ).coeff 1 = 0 := by
    change (Finsupp.single (0 : ℤ) c) 1 = 0
    simp
  rw [h1, h0] at hcoeff
  exact one_ne_zero hcoeff

end OMA.P_mo_237449

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := OMA.P_mo_237449.solution
