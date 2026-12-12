import OMAStatements.S_mo_164983

private lemma isCyclic_of_orderOf_eq_natCard {G : Type*} [Group G] [Finite G]
    (g : G) (hg : orderOf g = Nat.card G) : IsCyclic G := by
  have htop : Subgroup.zpowers g = ⊤ := by
    apply Subgroup.eq_top_of_le_card
    rw [Nat.card_zpowers, hg]
  rw [isCyclic_iff_exists_zpowers_eq_top]
  exact ⟨g, htop⟩

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, fun ⟨hc, hk⟩ => @IsKleinFour.not_isCyclic G _ hk hc⟩
  by_cases hc : IsCyclic G
  · exact Or.inl hc
  · refine Or.inr ⟨h, ?_⟩
    have hsq : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have hdvd : orderOf g ∣ 4 := h ▸ orderOf_dvd_natCard g
      have hpos : 0 < orderOf g := orderOf_pos g
      have hne4 : orderOf g ≠ 4 := fun h4 => hc (isCyclic_of_orderOf_eq_natCard g (h ▸ h4))
      have hle2 : orderOf g = 1 ∨ orderOf g = 2 := by
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases hord : orderOf g <;> simp_all
      rcases hle2 with h1 | h2
      · rw [orderOf_eq_one_iff.mp h1, one_pow]
      · rw [← h2, pow_orderOf_eq_one]
    have hdvd2 : Monoid.exponent G ∣ 2 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hsq
    have hnt : Nontrivial G := by
      letI := Fintype.ofFinite G
      have hcard : 1 < Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, h]
        decide
      exact Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hord_ne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
    have hord2 : orderOf g = 2 := by
      have hdv : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hsq g)
      have hpos : 0 < orderOf g := orderOf_pos g
      have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdv
      omega
    have h2dvd : 2 ∣ Monoid.exponent G := by
      rw [← hord2]
      exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one g)
    exact Nat.dvd_antisymm hdvd2 h2dvd
