import OMAStatements.S_mo_237449

-- Problem: mo-237449
-- Upstream: formal-conjectures statements/mo-237449.lean (declaration OMA.S_mo_237449.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. An isomorphism would send the unit T 1 to a unit of C[X], a constant, so X = C r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨e⟩
  have hu : IsUnit (e.symm (LaurentPolynomial.T 1)) := (LaurentPolynomial.isUnit_T 1).map e.symm
  have hp := Polynomial.eq_C_of_degree_eq_zero (Polynomial.isUnit_iff_degree_eq_zero.mp hu)
  have h1 : e (Polynomial.C ((e.symm (LaurentPolynomial.T 1)).coeff 0)) = LaurentPolynomial.T 1 := by
    rw [← hp]
    simp
  rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, LaurentPolynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← Polynomial.toLaurent_C, ← Polynomial.toLaurent_X] at h1
  exact Polynomial.X_ne_C _ (Polynomial.toLaurent_injective h1).symm
