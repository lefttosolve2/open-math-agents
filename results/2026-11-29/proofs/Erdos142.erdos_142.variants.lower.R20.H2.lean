import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20

/-! The interval `{1, 2, 3}` separates the two extremal functions in H2. -/

theorem OMA.disproof : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R20.H2 := by
  intro h
  let I := Finset.Icc 1 (3 : ℕ)
  have hcard : I.card = 3 := by decide
  have hencard : (I : Set ℕ).encard = 3 := by simp [hcard]
  have hfree4 : (I : Set ℕ).IsAPOfLengthFree 4 := by
    intro t ht hap
    have htcard : t.encard = 4 := hap.card
    have hle := Set.encard_mono ht
    rw [htcard, hencard] at hle
    norm_num at hle
  have hap3 : (I : Set ℕ).IsAPOfLength 3 := by
    refine ⟨1, 1, hencard, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
      refine ⟨x - 1, ?_, ?_⟩
      · exact_mod_cast (show x - 1 < 3 by omega)
      · simp only [nsmul_eq_mul, Nat.cast_id, mul_one]
        omega
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      apply Finset.mem_Icc.mpr
      simp only [nsmul_eq_mul, Nat.cast_id, mul_one]
      omega
  have hr4 : Erdos142.r 4 3 = 3 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨I, by rfl, hfree4, hcard⟩, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans_eq hcard
  have hr3 : Erdos142.r 3 3 ≤ 2 := by
    apply csSup_le'
    rintro n ⟨S, hS, hfree, rfl⟩
    have hne : S ≠ I := by
      intro heq
      rw [heq] at hfree
      exact hap3.not_isAPOfLengthFree (by norm_num) hfree
    have hlt : S.card < I.card := Finset.card_lt_card (ssubset_of_subset_of_ne hS hne)
    omega
  have hle := h 4 (by decide) 3
  omega
