import OMAStatements.S_mo_237449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hu : IsUnit (e.symm (LaurentPolynomial.T 1 : LaurentPolynomial ℂ)) :=
    (LaurentPolynomial.isUnit_T 1).map e.symm
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨r, -, hr⟩ := hu
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) = LaurentPolynomial.C r := by
    have h := congrArg e hr
    rw [AlgEquiv.apply_symm_apply] at h
    rw [← h, LaurentPolynomial.C_eq_algebraMap, ← AlgEquiv.commutes e r]
    rfl
  have h2 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 1) h1
  simp at h2
