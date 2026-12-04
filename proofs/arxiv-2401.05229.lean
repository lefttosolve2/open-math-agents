import OMAStatements.S_arxiv_2401_05229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ ⟨j, hj⟩
  set G := OMA.S_arxiv_2401_05229.OAb π O
  have hmem : OMA.S_arxiv_2401_05229.nilClass G ∈
      {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup G).lowerCentralSeries j = ⊥} := by
    apply Nat.sInf_mem
    refine ⟨max j 1, le_max_right _ _, ?_⟩
    exact le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone _ (le_max_left j 1)).trans hj.le)
  obtain ⟨h1, hn⟩ := hmem
  refine ⟨?_, ?_⟩
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    have hmap : ((⊤ : Subgroup π).lowerCentralSeries (OMA.S_arxiv_2401_05229.nilClass G)).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) = ⊥ := by
      apply le_bot_iff.mp
      calc _ ≤ (⊤ : Subgroup G).lowerCentralSeries (OMA.S_arxiv_2401_05229.nilClass G) :=
            Subgroup.lowerCentralSeries.map _ _
        _ = ⊥ := hn
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
    have hO : (⊤ : Subgroup π).lowerCentralSeries (OMA.S_arxiv_2401_05229.nilClass G) ≤ O :=
      hmap.trans inf_le_left
    refine inf_le_right.trans ?_
    show ⁅(⊤ : Subgroup π).lowerCentralSeries (OMA.S_arxiv_2401_05229.nilClass G), ⊤⁆ ≤ ⁅O, ⊤⁆
    exact Subgroup.commutator_mono hO le_rfl
  · apply Nat.sInf_le
    refine ⟨h1, ?_⟩
    exact le_bot_iff.mp ((Subgroup.derived_le_lower_central _).trans hn.le)
