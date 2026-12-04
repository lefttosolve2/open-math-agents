import OMAStatements.S_mo_242605
open Finset OMA.S_mo_242605 in
theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  intro p n k t hp hk hkn hpt
  have hsub : selections p n k ⊆
      (((Ioo 0 t).powersetCard (n - k + 1)) ×ˢ ((Ioo 0 p).powersetCard (k - 1))).image
        (fun q => q.1 ∪ q.2) := by
    intro s hs
    rw [selections, mem_filter, mem_powersetCard] at hs
    obtain ⟨⟨hsp, hcard⟩, _, hprod⟩ := hs
    have hbig : (s.filter (fun x => t ≤ x)).card ≤ k - 1 := by
      by_contra hcon
      have hk' : k ≤ (s.filter (fun x => t ≤ x)).card := by omega
      obtain ⟨u, hu, huc⟩ := Finset.exists_subset_card_eq hk'
      have h1 : (∏ x ∈ u, x) < p :=
        hprod u (mem_powersetCard.mpr ⟨hu.trans (filter_subset _ _), huc⟩)
      have h2 : t ^ u.card ≤ ∏ x ∈ u, x :=
        Finset.pow_card_le_prod u (fun x => x) t (fun x hx => (mem_filter.mp (hu hx)).2)
      rw [huc] at h2
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun x => t ≤ x)
    have hsmall : n - k + 1 ≤ (s.filter (fun x => ¬ t ≤ x)).card := by omega
    obtain ⟨a, ha, hac⟩ := Finset.exists_subset_card_eq hsmall
    have has : a ⊆ s := ha.trans (filter_subset _ _)
    rw [mem_image]
    refine ⟨(a, s \ a), ?_, Finset.union_sdiff_of_subset has⟩
    rw [mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨?_, hac⟩, ?_, ?_⟩
    · intro x hx
      have h1 := mem_filter.mp (ha hx)
      have h2 := mem_Ioo.mp (hsp h1.1)
      exact mem_Ioo.mpr ⟨h2.1, not_le.mp h1.2⟩
    · exact sdiff_subset.trans hsp
    · rw [Finset.card_sdiff_of_subset has]
      omega
  calc (selections p n k).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (t - 1).choose (n - k + 1) * (p - 1).choose (k - 1) := by
        rw [card_product, card_powersetCard, card_powersetCard, Nat.card_Ioo, Nat.card_Ioo]
        simp
