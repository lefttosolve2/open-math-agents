import OMAStatements.S_mo_241766

open OMA.S_mo_241766

theorem OMA.solution : type_of% @OMA.S_mo_241766.main := by
  intro α M k hrank I _
  classical
  have hpart1 : (∀ B, M.IsBase B → ∃ b, Represents I B b) ↔
      RankTest M I := by
    constructor
    · intro hrep J A hA hA_sub
      obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
      obtain ⟨b, hb_inj, hb_range, hb_mem⟩ := hrep B hB
      have hsub : A ⊆ b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k)) := by
        intro a ha
        obtain ⟨i, rfl⟩ : a ∈ Set.range b := hb_range.symm ▸ hAB ha
        exact ⟨i, by simpa using fun hi => (hA_sub ha).2 (Set.mem_biUnion hi (hb_mem i)), rfl⟩
      calc
        A.ncard ≤ (b '' ((Jᶜ : Finset (Fin k)) : Set (Fin k))).ncard :=
          Set.ncard_le_ncard hsub ((Jᶜ : Finset (Fin k)).finite_toSet.image b)
        _ ≤ ((Jᶜ : Finset (Fin k)) : Set (Fin k)).ncard :=
          Set.ncard_image_le (Jᶜ : Finset (Fin k)).finite_toSet
        _ = (Jᶜ : Finset (Fin k)).card := Set.ncard_coe_finset _
        _ = k - J.card := by
          rw [Finset.card_compl, Fintype.card_fin]
    · intro hRT B hB
      rcases hrank B hB with ⟨hB_fin, hB_card⟩
      let t : Fin k → Finset α := fun i => (hB_fin.subset Set.inter_subset_left : (B ∩ I i).Finite).toFinset
      have ht_mem : ∀ (i : Fin k) (a : α), a ∈ t i ↔ a ∈ B ∧ a ∈ I i := by
        intro i a
        simp [t]
      have hhall : ∀ J : Finset (Fin k), J.card ≤ (J.biUnion t).card := by
        intro J
        let U := ⋃ i ∈ J, I i
        have hU : (J.biUnion t : Set α) = B ∩ U := by
          ext a
          simp only [U, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion, ht_mem]
          aesop
        have hA := hRT J (B \ U) (hB.indep.subset Set.sdiff_subset)
          (Set.sdiff_subset_sdiff_left hB.subset_ground)
        have hJ : J.card ≤ k := by simpa using Finset.card_le_univ J
        have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard B U hB_fin
        rw [← hU, Set.ncard_coe_finset, hB_card] at hsum
        omega
      obtain ⟨b, hb_inj, hb_t⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
      have hb_sub : Set.range b ⊆ B := by
        rintro _ ⟨i, rfl⟩
        exact ((ht_mem i (b i)).mp (hb_t i)).1
      have hrange_card : (Set.range b).ncard = B.ncard := by
        rw [hB_card, Set.ncard_range_of_injective hb_inj, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hb_range : Set.range b = B :=
        Set.eq_of_subset_of_ncard_le hb_sub (le_of_eq hrange_card.symm) hB_fin
      exact ⟨b, hb_inj, hb_range, fun i => ((ht_mem i (b i)).mp (hb_t i)).2⟩
  refine ⟨hpart1, ?_⟩
  have huniq_iff : ∀ (B : Set α) (b : Fin k → α),
      Represents I B b →
      ((∀ b', Represents I B b' → b' = b) ↔ Rigid I b) := by
    intro B b ⟨hb_inj, hb_range, _⟩
    constructor
    · intro huniq p hp
      have hbp : Represents I B (b ∘ p) := by
        refine ⟨hb_inj.comp p.injective, ?_, hp⟩
        rw [Set.range_comp, p.range_eq_univ, Set.image_univ, hb_range]
      have heq : b ∘ p = b := huniq (b ∘ p) hbp
      exact Equiv.ext fun i => hb_inj (congrFun heq i)
    · intro hrig b' ⟨hb'_inj, hb'_range, hb'_mem⟩
      have hex_i (i : Fin k) : ∃ j, b j = b' i :=
        show b' i ∈ Set.range b from hb_range.symm ▸ hb'_range ▸ Set.mem_range_self i
      choose f hf using hex_i
      have hf_inj : Function.Injective f := fun i j h => hb'_inj (by rw [← hf i, ← hf j, h])
      let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hp : p = 1 := hrig p (fun i => by
        change b (f i) ∈ I i
        rw [hf]
        exact hb'_mem i)
      funext i
      simpa [hp] using (show b (p i) = b' i from hf i).symm
  constructor
  · intro hexu
    refine ⟨hpart1.mp (fun B hB => (hexu B hB).exists), fun B hB b hb => ?_⟩
    rcases hexu B hB with ⟨b₀, hb₀, huniq⟩
    have hb_eq : b = b₀ := huniq b hb
    subst hb_eq
    exact (huniq_iff B b hb).mp huniq
  · rintro ⟨hRT, hrig⟩ B hB
    obtain ⟨b, hb⟩ := hpart1.mpr hRT B hB
    exact ⟨b, hb, (huniq_iff B b hb).mpr (hrig B hB b hb)⟩
