import OMAStatements.S_mo_99150

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have mkEquiv : ∀ h : Polynomial ℚ, h ≠ C (h.coeff 0) →
      Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ ({h} : Set (Polynomial ℚ)) := by
    intro h hh
    have hdeg_pos : 0 < h.natDegree := by
      by_contra h0
      have hd0 : h.natDegree = 0 := by omega
      exact hh (Polynomial.eq_C_of_natDegree_eq_zero hd0)
    let φ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval h
    have hφ_comp : ∀ p : Polynomial ℚ, φ p = p.comp h := by
      intro p
      rw [show φ p = Polynomial.aeval h p from rfl, Polynomial.aeval_def, Polynomial.comp]
      rfl
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      rw [hφ_comp] at hp
      by_contra hp0
      by_cases hpd : p.natDegree = 0
      · have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpd
        rw [hpC, C_comp] at hp
        rw [hp] at hpC
        exact hp0 hpC
      · have hdeg := congrArg Polynomial.natDegree hp
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hdeg
        have : 0 < p.natDegree * h.natDegree := Nat.mul_pos (by omega) hdeg_pos
        omega
    have hrange : φ.range = Algebra.adjoin ℚ ({h} : Set (Polynomial ℚ)) := by
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ h).symm
    exact (AlgEquiv.ofInjective φ hφ_inj).trans (Subalgebra.equivOfEq _ _ hrange)
  exact ⟨(mkEquiv f hf).symm.trans (mkEquiv g hg)⟩
