import OMAStatements.S_mo_466197

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  let R := MvPolynomial (Fin d) k
  let f : R →ₐ[k] A := MvPolynomial.aeval a
  letI : Algebra R A := f.toRingHom.toAlgebra
  have hfa : Function.Injective f := ha
  change (Function.Injective f ∧ Module.Finite R A) ↔ ∀ x ∈ s, IsIntegral R x
  constructor
  · rintro ⟨_,h⟩ x _
    letI := h
    exact IsIntegral.of_finite R x
  · intro h
    letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
    let S := Algebra.adjoin R (s : Set A)
    have hS : Module.Finite R S :=
      Algebra.finite_adjoin_of_finite_of_isIntegral (R := R) s.finite_toSet h
    have hs' : (⊤ : Subalgebra k A) ≤ S.restrictScalars k := by
      rw [← hs]
      exact Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin hx)
    letI := hS
    refine ⟨hfa, Module.Finite.of_surjective S.val.toLinearMap ?_⟩
    intro x
    exact ⟨⟨x,hs' (show x ∈ (⊤ : Subalgebra k A) from trivial)⟩,rfl⟩
