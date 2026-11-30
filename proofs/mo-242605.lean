import OMAStatements.S_mo_242605

open Finset OMA.S_mo_242605

theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
  classical
  intro p n k t _ hk hkn hpow
  let A := (Ioo 0 t).powersetCard (n - k + 1)
  let B := (Ioo 0 p).powersetCard (k - 1)
  have hsub : selections p n k ⊆ (A ×ˢ B).image (fun ab => ab.1 ∪ ab.2) := by
    intro s hs
    have hs' := (mem_filter.mp hs)
    obtain ⟨hsp, hsn⟩ := mem_powersetCard.mp hs'.1
    let small := s.filter (· < t)
    let large := s.filter (t ≤ ·)
    have hlarge : large.card < k := by
      by_contra! h
      obtain ⟨u, hu, huk⟩ := exists_subset_card_eq h
      have hus : u ⊆ s := hu.trans (filter_subset _ _)
      have huProd : t ^ k ≤ ∏ x ∈ u, x := by
        rw [← huk, ← prod_const]
        exact prod_le_prod' (fun x hx => (mem_filter.mp (hu hx)).2)
      exact (not_lt_of_ge (hpow.trans huProd))
        (hs'.2.2 u (mem_powersetCard.mpr ⟨hus, huk⟩))
    have hcount : small.card + large.card = n := by
      calc
        small.card + large.card = s.card := by
          simpa only [small, large, not_lt] using
            (card_filter_add_card_filter_not (s := s) (p := (· < t)))
        _ = n := hsn
    obtain ⟨a, ha, hac⟩ := exists_subset_card_eq (show n - k + 1 ≤ small.card by omega)
    have has : a ⊆ s := ha.trans (filter_subset _ _)
    have hat : a ⊆ Ioo 0 t := by
      intro x hx
      exact mem_Ioo.mpr ⟨(mem_Ioo.mp (hsp (has hx))).1, (mem_filter.mp (ha hx)).2⟩
    refine mem_image.mpr ⟨(a, s \ a), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_powersetCard.mpr ⟨hat, hac⟩
    · exact mem_powersetCard.mpr
        ⟨(sdiff_subset (s := s) (t := a)).trans hsp, by rw [card_sdiff_of_subset has, hsn, hac]; omega⟩
    · exact union_sdiff_of_subset has
  calc
    (selections p n k).card ≤ ((A ×ˢ B).image (fun ab => ab.1 ∪ ab.2)).card := card_le_card hsub
    _ ≤ (A ×ˢ B).card := card_image_le
    _ = _ := by simp [A, B, Nat.card_Ioo]
