import OMAStatements.S_mo_237449
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hunit : IsUnit (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) :=
    LaurentPolynomial.isUnit_T 1
  have hunit' : IsUnit (e.symm (LaurentPolynomial.T 1)) :=
    hunit.map e.symm.toRingHom
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hunit'
  have heq : LaurentPolynomial.T (1 : ℤ) = (LaurentPolynomial.C c : LaurentPolynomial ℂ) := by
    have h1 := congr_arg e hc
    simp only [AlgEquiv.apply_symm_apply] at h1
    rw [← h1]
    simpa [Polynomial.algebraMap_eq] using e.commutes c
  have h1 := congr_arg (fun p : LaurentPolynomial ℂ => p.coeff 1) heq
  simp [LaurentPolynomial.C_apply] at h1
