import OMAStatements.S_mo_172159

open OMA.S_mo_172159

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro A _ _ k n t enc
  have htri : ∀ a b c : Fin n → A,
      hammingDist a c ≤ hammingDist a b + hammingDist b c := by
    intro a b c
    unfold hammingDist
    calc (errorSet a c).card
        ≤ (errorSet a b ∪ errorSet b c).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
          by_contra h
          push Not at h
          exact hi (h.1.trans h.2)
      _ ≤ (errorSet a b).card + (errorSet b c).card := Finset.card_union_le _ _
  have hsymm : ∀ a b : Fin n → A, errorSet a b = errorSet b a := by
    intro a b
    ext i
    simp [errorSet, ne_comm]
  have hclassic : ∀ t' : ℕ, 2 ≤ Fintype.card A →
      (ClassicCorrectable enc t' ↔ ∀ c₁ c₂, c₁ ≠ c₂ → 2 * t' + 1 ≤ hammingDist (enc c₁) (enc c₂)) := by
    intro t' hcard
    have hA_ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    constructor
    · rintro ⟨dec, hdec⟩ c₁ c₂ hne
      by_contra hlt
      push Not at hlt
      have hE : (errorSet (enc c₁) (enc c₂)).card ≤ 2 * t' := by
        unfold hammingDist at hlt
        omega
      set E := errorSet (enc c₁) (enc c₂)
      change E.card ≤ 2 * t' at hE
      obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right t' E.card)
      let b : Fin n → A := fun i => if i ∈ S then enc c₂ i else enc c₁ i
      have hb1 : (errorSet (enc c₁) b).card ≤ t' := by
        have hsub : errorSet (enc c₁) b ⊆ S := by
          intro i hi
          simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b] at hi
          by_contra hiS
          rw [if_neg hiS] at hi
          exact hi rfl
        exact (Finset.card_le_card hsub).trans (hScard ▸ Nat.min_le_left _ _)
      have hb2 : (errorSet (enc c₂) b).card ≤ t' := by
        have hsub : errorSet (enc c₂) b ⊆ E \ S := by
          intro i hi
          simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b] at hi
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · simp only [E, errorSet, Finset.mem_filter, Finset.mem_univ, true_and]
            intro heq
            by_cases hiS : i ∈ S
            · rw [if_pos hiS] at hi; exact hi rfl
            · rw [if_neg hiS] at hi; exact hi heq.symm
          · intro hiS
            rw [if_pos hiS] at hi
            exact hi rfl
        have hcard_diff : (E \ S).card = E.card - S.card := Finset.card_sdiff_of_subset hSE
        have hle := Finset.card_le_card hsub
        omega
      have h1 := hdec c₁ b hb1
      have h2 := hdec c₂ b hb2
      exact hne (h1.symm.trans h2)
    · intro hdist
      have hdef : Fin k → A := fun _ => Classical.arbitrary A
      let _ : ∀ b : Fin n → A, Decidable (∃ c, (errorSet (enc c) b).card ≤ t') :=
        fun _ => Classical.propDecidable _
      refine ⟨fun b => if h : ∃ c, (errorSet (enc c) b).card ≤ t' then Classical.choose h else hdef, ?_⟩
      intro c b hcb
      have hex : ∃ c', (errorSet (enc c') b).card ≤ t' := ⟨c, hcb⟩
      dsimp only
      rw [dif_pos hex]
      by_contra hne
      have hch := Classical.choose_spec hex
      have h1 := hdist _ c hne
      have h2 := htri (enc (Classical.choose hex)) b (enc c)
      unfold hammingDist at h1 h2
      rw [hsymm b (enc c)] at h2
      omega
  have herasure : ∀ t' : ℕ, 2 ≤ Fintype.card A →
      (ErasureCorrectable enc t' ↔ ∀ c₁ c₂, c₁ ≠ c₂ → t' + 1 ≤ hammingDist (enc c₁) (enc c₂)) := by
    intro t' hcard
    have hA_ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    constructor
    · rintro ⟨dec, hdec⟩ c₁ c₂ hne
      by_contra hlt
      push Not at hlt
      have hE : (errorSet (enc c₁) (enc c₂)).card ≤ t' := by
        unfold hammingDist at hlt
        omega
      set E := errorSet (enc c₁) (enc c₂)
      change E.card ≤ t' at hE
      have h1 := hdec c₁ (enc c₂) E (Finset.Subset.rfl) hE
      have h2 := hdec c₂ (enc c₂) E (by simp [errorSet]) hE
      exact hne (h1.symm.trans h2)
    · intro hdist
      have hdef : Fin k → A := fun _ => Classical.arbitrary A
      let _ : ∀ (b : Fin n → A) (S : Finset (Fin n)), Decidable (∃ c, errorSet (enc c) b ⊆ S) :=
        fun _ _ => Classical.propDecidable _
      refine ⟨fun b S => if h : ∃ c, errorSet (enc c) b ⊆ S then Classical.choose h else hdef, ?_⟩
      intro c b S hsub hScard
      have hex : ∃ c', errorSet (enc c') b ⊆ S := ⟨c, hsub⟩
      dsimp only
      rw [dif_pos hex]
      by_contra hne
      have hch := Classical.choose_spec hex
      have h1 := hdist _ c hne
      have hsub2 : errorSet (enc (Classical.choose hex)) (enc c) ⊆ S := by
        intro i hi
        have hi' : enc (Classical.choose hex) i ≠ enc c i := (Finset.mem_filter.mp hi).2
        by_cases hbi : enc (Classical.choose hex) i = b i
        · apply hsub
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hci => hi' (hbi.trans hci.symm)⟩
        · apply hch
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
      have hle : hammingDist (enc (Classical.choose hex)) (enc c) ≤ S.card :=
        Finset.card_le_card hsub2
      unfold hammingDist at h1 hle
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro hcard
    refine ⟨hclassic t hcard, herasure t hcard, ?_⟩
    rw [hclassic t hcard, herasure (2 * t) hcard]
  · intro hcard3
    have hcard2 : 2 ≤ Fintype.card A := by omega
    have hknown : ∀ t' : ℕ, KnownErrorSetCorrectable enc t' ↔
        ∀ c₁ c₂, c₁ ≠ c₂ → t' + 1 ≤ hammingDist (enc c₁) (enc c₂) := by
      intro t'
      constructor
      · rintro ⟨dec, hdec⟩ c₁ c₂ hne
        by_contra hlt
        push Not at hlt
        have hE : (errorSet (enc c₁) (enc c₂)).card ≤ t' := by
          unfold hammingDist at hlt
          omega
        set E := errorSet (enc c₁) (enc c₂)
        change E.card ≤ t' at hE
        have hex_third : ∀ x y : A, ∃ z : A, z ≠ x ∧ z ≠ y := by
          intro x y
          have hlt3 : ({x, y} : Finset A).card < (Finset.univ : Finset A).card := by
            rw [Finset.card_univ]
            have hle2 : ({x, y} : Finset A).card ≤ 2 := Finset.card_le_two
            omega
          obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact ⟨z, hz⟩
        let b : Fin n → A := fun i =>
          if i ∈ E then Classical.choose (hex_third (enc c₁ i) (enc c₂ i)) else enc c₁ i
        have hb1 : errorSet (enc c₁) b = E := by
          ext i
          simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b]
          by_cases hi : i ∈ E
          · rw [if_pos hi]
            have hspec := Classical.choose_spec (hex_third (enc c₁ i) (enc c₂ i))
            simp [hi, hspec.1.symm]
          · rw [if_neg hi]; simp [hi]
        have hb2 : errorSet (enc c₂) b = E := by
          ext i
          simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b]
          by_cases hi : i ∈ E
          · rw [if_pos hi]
            have hspec := Classical.choose_spec (hex_third (enc c₁ i) (enc c₂ i))
            simp [hi, hspec.2.symm]
          · rw [if_neg hi]
            have heq : enc c₁ i = enc c₂ i := by
              simp only [E, errorSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
              exact hi
            simp [hi, heq]
        have h1 := hdec c₁ b (hb1 ▸ hE)
        have h2 := hdec c₂ b (hb2 ▸ hE)
        rw [hb1] at h1
        rw [hb2] at h2
        exact hne (h1.symm.trans h2)
      · intro hdist
        obtain ⟨dec, hdec⟩ := (herasure t' hcard2).mpr hdist
        exact ⟨dec, fun c b hcb => hdec c b (errorSet (enc c) b) Finset.Subset.rfl hcb⟩
    refine ⟨hknown t, ?_⟩
    rw [hclassic t hcard2, hknown (2 * t)]
  · intro hcard2
    have hA_ne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    constructor
    · rintro ⟨dec, hdec⟩ c₁ c₂ heq
      have h1 := hdec c₁ (enc c₁) (by simp [errorSet])
      have h2 := hdec c₂ (enc c₁) (by simp [errorSet, heq])
      have he1 : errorSet (enc c₁) (enc c₁) = ∅ := by simp [errorSet]
      have he2 : errorSet (enc c₂) (enc c₁) = ∅ := by simp [errorSet, heq]
      rw [he1] at h1
      rw [he2] at h2
      exact h1.symm.trans h2
    · intro hinj
      have hdef : Fin k → A := fun _ => Classical.arbitrary A
      let _ : ∀ (b : Fin n → A) (E : Finset (Fin n)), Decidable (∃ c, errorSet (enc c) b = E) :=
        fun _ _ => Classical.propDecidable _
      refine ⟨fun b E => if h : ∃ c, errorSet (enc c) b = E then Classical.choose h else hdef, ?_⟩
      intro c b _
      have hex : ∃ c', errorSet (enc c') b = errorSet (enc c) b := ⟨c, rfl⟩
      dsimp only
      rw [dif_pos hex]
      have hch := Classical.choose_spec hex
      apply hinj
      funext i
      by_cases hi : i ∈ errorSet (enc c) b
      · have h1 : enc c i ≠ b i := (Finset.mem_filter.mp hi).2
        have h2 : enc (Classical.choose hex) i ≠ b i := by
          rw [← hch] at hi
          exact (Finset.mem_filter.mp hi).2
        by_contra hne
        have h3 : ({enc (Classical.choose hex) i, enc c i, b i} : Finset A).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h1]
          · simp [hne, h2]
        have hle : ({enc (Classical.choose hex) i, enc c i, b i} : Finset A).card ≤ Fintype.card A :=
          Finset.card_le_univ _
        omega
      · have h1 : enc c i = b i := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have h2 : enc (Classical.choose hex) i = b i := by
          rw [← hch] at hi
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        exact h2.trans h1.symm
