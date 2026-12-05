import OMAStatements.S_mo_237449

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hu : IsUnit (e.symm (LaurentPolynomial.T 1)) := (LaurentPolynomial.isUnit_T 1).map e.symm
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hu
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) = algebraMap ℂ (LaurentPolynomial ℂ) c := by
    have h1 := congrArg e hc
    rw [e.apply_symm_apply] at h1
    rw [← h1]
    exact e.commutes c
  change (AddMonoidAlgebra.single 1 1 : LaurentPolynomial ℂ) = AddMonoidAlgebra.single 0 c at hT
  have h := congrArg (fun f : LaurentPolynomial ℂ => f.coeff 1) hT
  simp at h
