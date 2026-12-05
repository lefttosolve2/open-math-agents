import OMAStatements.S_mo_466197

theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  let P := MvPolynomial (Fin d) k
  let f : P →ₐ[k] A := MvPolynomial.aeval a
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have hs' : Algebra.adjoin P (s : Set A) = ⊤ := by
    apply Subalgebra.restrictScalars_injective k
    rw [Algebra.Subalgebra.restrictScalars_adjoin, hs, sup_top_eq, Subalgebra.restrictScalars_top]
  constructor
  · rintro ⟨_, hf⟩ x _
    exact IsIntegral.of_finite P x
  · intro h
    refine ⟨ha, ?_⟩
    exact ⟨by
      apply hs' ▸ fg_adjoin_of_finite s.finite_toSet
      exact fun x hx => h x hx⟩
