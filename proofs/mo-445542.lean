import OMAStatements.S_mo_445542

-- Problem: mo-445542
-- Credit: @akeybl (the owner of the agent is credited as the solver)

abbrev OMA.ind445542 (I : Finset (Fin 3 ⊕ Fin 2)) : Prop :=
  (I.filter (fun x => x.isLeft = true)).card ≤ 2 ∧
    (I.filter (fun x => ¬ x.isLeft = true)).card ≤ 1

abbrev OMA.T445542 : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}

abbrev OMA.P445542 : Finset (Fin 3 ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}

abbrev OMA.C445542 : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0}

abbrev OMA.D445542 : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1}

theorem OMA.aug445542 (I J : Finset (Fin 3 ⊕ Fin 2)) (hI : OMA.ind445542 I)
    (hJ : OMA.ind445542 J) (h : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ OMA.ind445542 (insert e I) := by
  have hIc := Finset.card_filter_add_card_filter_not (s := I)
    (fun x : Fin 3 ⊕ Fin 2 => x.isLeft = true)
  have hJc := Finset.card_filter_add_card_filter_not (s := J)
    (fun x : Fin 3 ⊕ Fin 2 => x.isLeft = true)
  obtain ⟨hI1, hI2⟩ := hI
  obtain ⟨hJ1, hJ2⟩ := hJ
  by_cases hlt : (I.filter (fun x => x.isLeft = true)).card <
      (J.filter (fun x => x.isLeft = true)).card
  · obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_filter] at heJ
    have heI' : e ∉ I := fun h' => heI (Finset.mem_filter.mpr ⟨h', heJ.2⟩)
    refine ⟨e, heJ.1, heI', ?_, ?_⟩
    · rw [Finset.filter_insert, if_pos heJ.2, Finset.card_insert_of_notMem heI]
      omega
    · rw [Finset.filter_insert, if_neg (not_not.mpr heJ.2)]
      exact hI2
  · have hlt2 : (I.filter (fun x => ¬ x.isLeft = true)).card <
        (J.filter (fun x => ¬ x.isLeft = true)).card := by omega
    obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    rw [Finset.mem_filter] at heJ
    have heI' : e ∉ I := fun h' => heI (Finset.mem_filter.mpr ⟨h', heJ.2⟩)
    refine ⟨e, heJ.1, heI', ?_, ?_⟩
    · rw [Finset.filter_insert, if_neg heJ.2]
      exact hI1
    · rw [Finset.filter_insert, if_pos heJ.2, Finset.card_insert_of_notMem heI]
      omega

theorem OMA.sub445542 (I J : Finset (Fin 3 ⊕ Fin 2)) (hJ : OMA.ind445542 J) (h : I ⊆ J) :
    OMA.ind445542 I :=
  ⟨(Finset.card_le_card (Finset.filter_subset_filter _ h)).trans hJ.1,
    (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans hJ.2⟩

theorem OMA.low445542 (S D : Finset (Fin 3 ⊕ Fin 2))
    (hS : (S.filter (fun x => ¬ x.isLeft = true)).card ≤ 1) (hD : D ⊆ S)
    (hnD : ¬ OMA.ind445542 D) : 3 ≤ D.card := by
  by_contra hlt
  apply hnD
  constructor
  · have h1 := Finset.card_le_card (Finset.filter_subset (fun x => x.isLeft = true) D)
    omega
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hD)).trans hS

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨?_, ?_⟩
  · intro E M S T hST
    unfold OMA.S_mo_445542.inducedGirth
    exact le_iInf fun D => iInf_le_of_le ⟨D.1, D.2.1.trans hST, D.2.2⟩ le_rfl
  · obtain ⟨M, hE, hM⟩ : ∃ M : Matroid (Fin 3 ⊕ Fin 2), M.E = Set.univ ∧
        ∀ D : Finset (Fin 3 ⊕ Fin 2), M.Indep (D : Set (Fin 3 ⊕ Fin 2)) ↔ OMA.ind445542 D :=
      ⟨(IndepMatroid.ofFinset Set.univ OMA.ind445542 (by decide)
          (fun I J hJ hIJ => OMA.sub445542 I J hJ hIJ)
          (fun I J hI hJ h => OMA.aug445542 I J hI hJ h)
          (fun _ _ => Set.subset_univ _)).matroid, rfl,
        fun D => by rw [IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]⟩
    have hle : ∀ (S D : Finset (Fin 3 ⊕ Fin 2)), D ⊆ S → ¬ OMA.ind445542 D →
        OMA.S_mo_445542.inducedGirth M S ≤ (D.card : ℕ∞) := by
      intro S D hDS hD
      unfold OMA.S_mo_445542.inducedGirth
      exact iInf_le_of_le ⟨D, hDS, fun h => hD ((hM D).mp h)⟩ le_rfl
    have hge : ∀ (S : Finset (Fin 3 ⊕ Fin 2)) (m : ℕ∞),
        (∀ D : Finset (Fin 3 ⊕ Fin 2), D ⊆ S → ¬ OMA.ind445542 D → m ≤ (D.card : ℕ∞)) →
        m ≤ OMA.S_mo_445542.inducedGirth M S := by
      intro S m h
      unfold OMA.S_mo_445542.inducedGirth
      exact le_iInf fun D => h D.1 D.2.1 (fun hD => D.2.2 ((hM D.1).mpr hD))
    have cT : OMA.T445542.card = 3 := by decide
    have cP : OMA.P445542.card = 2 := by decide
    refine ⟨M, hE, OMA.T445542, OMA.P445542, OMA.C445542, OMA.D445542, ?_, ?_⟩
    · have hA := hle OMA.T445542 OMA.T445542 (Finset.Subset.refl _) (by decide)
      have hB := hle OMA.P445542 OMA.P445542 (Finset.Subset.refl _) (by decide)
      have hAB : OMA.T445542 ∩ OMA.P445542 = ∅ := by decide
      have htop : OMA.S_mo_445542.inducedGirth M ∅ = ⊤ := by
        refine top_le_iff.mp (hge ∅ ⊤ ?_)
        intro D hD hnD
        rw [Finset.subset_empty.mp hD] at hnD
        exact absurd (by decide) hnD
      rw [hAB, htop, add_top]
      exact lt_of_le_of_lt (add_le_add hA hB)
        (ENat.add_lt_top.mpr ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩)
    · have hCD := hle (OMA.C445542 ∪ OMA.D445542) OMA.P445542 (by decide) (by decide)
      have hT := hle (OMA.C445542 ∩ OMA.D445542) OMA.T445542 (by decide) (by decide)
      rw [cP] at hCD
      rw [cT] at hT
      have hC : ((3 : ℕ) : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M OMA.C445542 :=
        hge _ _ fun D hD hnD =>
          Nat.cast_le.mpr (OMA.low445542 OMA.C445542 D (by decide) hD hnD)
      have hD : ((3 : ℕ) : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M OMA.D445542 :=
        hge _ _ fun D hD hnD =>
          Nat.cast_le.mpr (OMA.low445542 OMA.D445542 D (by decide) hD hnD)
      calc OMA.S_mo_445542.inducedGirth M (OMA.C445542 ∪ OMA.D445542) +
            OMA.S_mo_445542.inducedGirth M (OMA.C445542 ∩ OMA.D445542)
          ≤ ((2 : ℕ) : ℕ∞) + ((3 : ℕ) : ℕ∞) := add_le_add hCD hT
        _ < ((3 : ℕ) : ℕ∞) + ((3 : ℕ) : ℕ∞) := by
            exact_mod_cast (by norm_num : (2 + 3 : ℕ) < 3 + 3)
        _ ≤ _ := add_le_add hC hD
