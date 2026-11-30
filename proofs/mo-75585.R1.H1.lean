import OMAReductions.R_mo_75585_R1

open Finset OMA.S_mo_75585

private theorem generatedPowersetCard (T : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    gen (T.powersetCard k) = (Icc k T.card).biUnion (fun j => T.powersetCard j) := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hS
    obtain ⟨hsub, ⟨A, hA⟩⟩ := mem_filter.mp hG
    have hGT : G ⊆ T.powersetCard k := mem_powerset.mp hsub
    have hcover : G.sup id ⊆ T :=
      Finset.sup_le fun B hB => (mem_powersetCard.mp (hGT hB)).1
    have hAS : A ⊆ G.sup id := Finset.le_sup (f := id) hA
    have hlower : k ≤ (G.sup id).card := by
      rw [← (mem_powersetCard.mp (hGT hA)).2]
      exact card_le_card hAS
    exact mem_biUnion.mpr ⟨(G.sup id).card, mem_Icc.mpr ⟨hlower, card_le_card hcover⟩,
      mem_powersetCard.mpr ⟨hcover, rfl⟩⟩
  · intro hS
    obtain ⟨j, hj, hSj⟩ := mem_biUnion.mp hS
    obtain ⟨hST, hcard⟩ := mem_powersetCard.mp hSj
    have hkS : k ≤ S.card := hcard ▸ (mem_Icc.mp hj).1
    refine mem_image.mpr ⟨S.powersetCard k, mem_filter.mpr
      ⟨mem_powerset.mpr (powersetCard_mono hST), powersetCard_nonempty.mpr hkS⟩, ?_⟩
    rw [sup_eq_biUnion]
    exact powersetCard_biUnion hk.ne' hkS

theorem OMA.solution : OMA.R_mo_75585_R1.H1 := by
  classical
  intro n k hk _ F hcount huniform hsupport
  obtain ⟨T, hT, hsize⟩ := Infinite.exists_superset_card_eq (F.sup id) n hsupport
  have hfull : F = T.powersetCard k := by
    apply eq_of_subset_of_card_le
    · intro A hA
      have hAUnion : A ⊆ F.sup id := Finset.le_sup (f := id) hA
      exact mem_powersetCard.mpr ⟨hAUnion.trans hT, huniform A hA⟩
    · rw [card_powersetCard, hsize, hcount]
  have hgenerated : (gen F).card = ∑ j ∈ Icc k n, n.choose j := by
    rw [hfull, generatedPowersetCard T k hk,
      card_biUnion (T.pairwise_disjoint_powersetCard.set_pairwise _)]
    simp only [card_powersetCard, hsize]
  exact ⟨hgenerated.ge, ⟨fun _ => ⟨T, hsize, hfull⟩, fun _ => hgenerated⟩⟩
