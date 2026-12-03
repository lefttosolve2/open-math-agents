import OMAStatements.S_mo_99150

namespace OMA.P_mo_99150

open OMA.S_mo_99150

theorem solution : ∀ f g : Polynomial ℚ,
    f ≠ Polynomial.C (f.coeff 0) → g ≠ Polynomial.C (g.coeff 0) →
    Nonempty (Algebra.adjoin ℚ {f} ≃ₐ[ℚ] Algebra.adjoin ℚ {g}) := by
  intro f g hf hg
  have hiso : ∀ h : Polynomial ℚ, h ≠ Polynomial.C (h.coeff 0) →
      Nonempty (Polynomial ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ ({h} : Set (Polynomial ℚ))) := by
    intro h hh
    have hdeg : 0 < h.natDegree := by
      by_contra h0
      have h0' : h.natDegree = 0 := by omega
      exact hh (Polynomial.eq_C_of_natDegree_eq_zero h0')
    let φ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval h
    have hinj : Function.Injective φ := by
      intro p q hpq
      have hsub : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      by_contra hne
      have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr hne
      have hcomp : φ (p - q) = (p - q).comp h := rfl
      rw [hcomp] at hsub
      have hd := congr_arg Polynomial.natDegree hsub
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hd
      have hpq_deg : (p - q).natDegree = 0 := by
        rcases mul_eq_zero.mp hd with h1 | h2
        · exact h1
        · omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hpq_deg
      rw [hC, Polynomial.C_comp] at hsub
      exact hpq0 (by rw [hC, hsub])
    have hrange : φ.range = Algebra.adjoin ℚ ({h} : Set (Polynomial ℚ)) := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨(AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)⟩
  obtain ⟨ef⟩ := hiso f hf
  obtain ⟨eg⟩ := hiso g hg
  exact ⟨ef.symm.trans eg⟩

end OMA.P_mo_99150

theorem OMA.solution : type_of% @OMA.S_mo_99150.main := OMA.P_mo_99150.solution
