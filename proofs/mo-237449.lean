import OMAStatements.S_mo_237449

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hunit : IsUnit (e.symm (LaurentPolynomial.T 1 : LaurentPolynomial ℂ)) :=
    (LaurentPolynomial.isUnit_T 1).map e.symm.toRingHom
  obtain ⟨c, hc, hp⟩ := Polynomial.isUnit_iff.mp hunit
  have hconst (c : ℂ) : e (Polynomial.C c) = LaurentPolynomial.C c := by
    change e (algebraMap ℂ (Polynomial ℂ) c) = algebraMap ℂ (LaurentPolynomial ℂ) c
    exact e.commutes c
  have hh : LaurentPolynomial.C c = (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) := by
    calc
      LaurentPolynomial.C c = e (Polynomial.C c) := (hconst c).symm
      _ = e (e.symm (LaurentPolynomial.T 1)) := by rw [hp]
      _ = LaurentPolynomial.T 1 := e.apply_symm_apply _
  have hcoeff := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) hh
  simp [LaurentPolynomial.C_apply, LaurentPolynomial.T_apply] at hcoeff