import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- Credit: @defvs


namespace OMA.H2Cover

open MvPolynomial

/-- A product of irreducible bivariate real polynomials has total degree at least the number
of factors. -/
lemma card_le_totalDegree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ g ∈ s, Irreducible g) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ g ∈ s, Irreducible g := fun g hg => hs g (Multiset.mem_cons_of_mem hg)
    have hp0 : s.prod ≠ 0 :=
      Multiset.prod_ne_zero (fun h0 => not_irreducible_zero (hs' 0 h0))
    rw [Multiset.prod_cons, totalDegree_mul_of_isDomain ha.ne_zero hp0, Multiset.card_cons]
    have h1 : 1 ≤ a.totalDegree := by
      by_contra h
      have h0 : a.totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C] at h0
      apply ha.not_isUnit
      have hc : coeff 0 a ≠ 0 := by
        intro hc
        rw [hc, map_zero] at h0
        exact ha.ne_zero h0
      rw [h0]
      exact (Ne.isUnit hc).map C
    have := ih hs'
    omega

end OMA.H2Cover

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro d F hF hdeg
  classical
  refine ⟨(UniqueFactorizationMonoid.factors F).toFinset, ?_, ?_, ?_⟩
  · have hassoc := UniqueFactorizationMonoid.factors_prod hF
    have h1 := OMA.H2Cover.card_le_totalDegree (UniqueFactorizationMonoid.factors F)
      (fun g hg => UniqueFactorizationMonoid.irreducible_of_factor g hg)
    have h2 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF
    exact (Multiset.toFinset_card_le _).trans (h1.trans (h2.trans hdeg))
  · intro g hg
    rw [Multiset.mem_toFinset] at hg
    have hgd := UniqueFactorizationMonoid.dvd_of_mem_factors hg
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor g hg,
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hgd hF).trans hdeg, hgd⟩
  · intro p hp
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF
    rw [← hu, map_mul, map_multiset_prod] at hp
    have hu0 : MvPolynomial.eval (fun i => p i) (u : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
      ((Units.isUnit u).map (MvPolynomial.eval (fun i => p i))).ne_zero
    have hprod : (Multiset.map (MvPolynomial.eval (fun i => p i))
        (UniqueFactorizationMonoid.factors F)).prod = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact h
      · exact absurd h hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨g, hg, hg0⟩ := hprod
    exact ⟨g, Multiset.mem_toFinset.mpr hg, hg0⟩
