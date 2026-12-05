import OMAStatements.S_mo_99150

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have inj : ∀ q : Polynomial ℚ, q ≠ Polynomial.C (q.coeff 0) →
      Function.Injective (Polynomial.aeval q : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ) := by
    intro q hq p r h
    apply sub_eq_zero.mp
    have hc : (p-r).comp q = 0 := by
      rw [Polynomial.sub_comp, Polynomial.comp_eq_aeval, Polynomial.comp_eq_aeval, h, sub_self]
    rcases Polynomial.comp_eq_zero_iff.mp hc with hp | ⟨_, he⟩
    · exact hp
    · exact False.elim (hq he)
  have ef : Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {f} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact AlgEquiv.ofInjective (Polynomial.aeval f) (inj f hf)
  have eg : Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {g} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact AlgEquiv.ofInjective (Polynomial.aeval g) (inj g hg)
  exact ⟨ef.symm.trans eg⟩