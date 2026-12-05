import OMAStatements.S_arxiv_2401_05229

open OMA.S_arxiv_2401_05229

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ ⟨j, hj⟩
  have hne : (j + 1) ∈ {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup (OAb π O)).lowerCentralSeries j = ⊥} :=
    ⟨by omega, le_bot_iff.1 ((Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ j)).trans hj.le)⟩
  obtain ⟨hn1, hnbot⟩ := Nat.sInf_mem ⟨_, hne⟩
  have hk : (⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O)) ≤ O := by
    have h0 : ((⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O))).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact hnbot
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h0
    exact h0.trans inf_le_left
  constructor
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    calc O ⊓ (⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O) + 1)
        ≤ (⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O) + 1) := inf_le_right
      _ = ⁅(⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O)), ⊤⁆ :=
          Subgroup.lowerCentralSeries_succ _ _
      _ ≤ ⁅O, ⊤⁆ := Subgroup.commutator_mono hk le_rfl
  · apply Nat.sInf_le
    exact ⟨hn1, le_bot_iff.1 ((Subgroup.derived_le_lower_central _).trans hnbot.le)⟩
