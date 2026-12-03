import OMAStatements.S_mo_99150

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := by
  intro f g hf hg
  have e (p : Polynomial ℚ) (hp : p ≠ C (p.coeff 0)) :
      Nonempty (Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ {p}) := by
    have hdeg : p.natDegree ≠ 0 := fun h => hp (eq_C_of_natDegree_eq_zero h)
    have hc : p.leadingCoeff ≠ 0 := by
      intro h
      exact hdeg (by simp [leadingCoeff_eq_zero.mp h])
    have htrans : Transcendental ℚ p :=
      p.transcendental hdeg (mem_nonZeroDivisors_of_ne_zero hc)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨AlgEquiv.ofInjective (aeval p) (transcendental_iff_injective.mp htrans)⟩
  obtain ⟨ef⟩ := e f hf
  obtain ⟨eg⟩ := e g hg
  exact ⟨ef.symm.trans eg⟩
