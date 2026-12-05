import OMAStatements.S_mo_99150

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have equiv (h : Polynomial ℚ) (hh : h ≠ Polynomial.C (h.coeff 0)) :
      Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {h} := by
    have injective : Function.Injective (Polynomial.aeval (R := ℚ) h) := by
      apply (injective_iff_map_eq_zero _).2
      intro p hp
      rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.comp] at hp
      exact (Polynomial.comp_eq_zero_iff.mp hp).resolve_right fun hc => hh hc.2
    exact (AlgEquiv.ofInjective _ injective).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℚ h).symm)
  exact ⟨(equiv f hf).symm.trans (equiv g hg)⟩
