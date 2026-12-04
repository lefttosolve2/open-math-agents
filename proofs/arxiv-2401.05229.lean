import OMAStatements.S_arxiv_2401_05229

open OMA.S_arxiv_2401_05229

lemma opus54_lcs_map (G H : Type) [Group G] [Group H] (f : G →* H) (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map f ≤ (⊤ : Subgroup H).lowerCentralSeries n := by
  induction n with
  | zero => simp [Subgroup.lowerCentralSeries]
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih le_top

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ hj
  obtain ⟨j, hj⟩ := hj
  set G := OAb π O
  have hne : Set.Nonempty {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup G).lowerCentralSeries j = ⊥} := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · refine ⟨1, le_refl 1, ?_⟩
      subst h0
      have h1 := Subgroup.lowerCentralSeries_succ (⊤ : Subgroup G) 0
      rw [zero_add] at h1
      rw [h1, hj]
      exact Subgroup.commutator_bot_left _
    · exact ⟨j, hpos, hj⟩
  have hmem := Nat.sInf_mem hne
  set n := nilClass G with hn
  have hmem' : 1 ≤ n ∧ (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := hmem
  refine ⟨?_, ?_⟩
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    have hle : (⊤ : Subgroup π).lowerCentralSeries n ≤ O := by
      have hm := opus54_lcs_map π G (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) n
      rw [hmem'.2, Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at hm
      exact le_trans hm inf_le_left
    calc O ⊓ (⊤ : Subgroup π).lowerCentralSeries (n + 1)
        ≤ (⊤ : Subgroup π).lowerCentralSeries (n + 1) := inf_le_right
      _ = ⁅(⊤ : Subgroup π).lowerCentralSeries n, ⊤⁆ := Subgroup.lowerCentralSeries_succ _ _
      _ ≤ ⁅O, ⊤⁆ := Subgroup.commutator_mono hle le_rfl
  · apply Nat.sInf_le
    refine ⟨hmem'.1, ?_⟩
    exact le_bot_iff.mp (le_trans (Subgroup.derived_le_lower_central n) hmem'.2.le)
