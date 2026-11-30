import OMAStatements.S_mo_138313

open Finset OMA.S_mo_138313

private theorem redFirst_iff_prefix (N n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    redFirst N n S ↔ n ≤ (S ∩ range (min N (2 * n - 1))).card := by
  let w := min N (2 * n - 1)
  change redFirst N n S ↔ n ≤ (S ∩ range w).card
  have hpartition : (range w \ S).card + (S ∩ range w).card = w := by
    simpa [inter_comm] using card_sdiff_add_card_inter (range w) S
  constructor
  · rintro ⟨m, hmN, hmR, hmB⟩
    by_cases hmw : m ≤ w
    · exact hmR.trans (card_le_card (inter_subset_inter_left (range_mono hmw)))
    · have hblue : (range w \ S).card < n :=
        (card_le_card (sdiff_subset_sdiff_left S (range_mono (le_of_not_ge hmw)))).trans_lt hmB
      have hw : w = 2 * n - 1 := by
        have ht : 2 * n - 1 ≤ N := by
          by_contra h
          exact hmw (by simpa [w, min_eq_left (le_of_not_ge h)] using hmN)
        exact min_eq_right ht
      omega
  · intro hred
    have hw : w ≤ 2 * n - 1 := min_le_right _ _
    exact ⟨w, min_le_left _ _, hred, by omega⟩

private theorem card_prefix_fiber (A T : Finset ℕ) (hAT : A ⊆ T) (R j : ℕ)
    (hj : j ≤ R) :
    ((T.powersetCard R).filter (fun S => (S ∩ A).card = j)).card =
      A.card.choose j * (T.card - A.card).choose (R - j) := by
  rw [← card_sdiff_of_subset hAT, ← card_powersetCard j A,
    ← card_powersetCard (R - j) (T \ A), ← card_product]
  refine card_nbij' (fun S => (S ∩ A, S \ A)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    have ⟨hsize, hSA⟩ := mem_filter.mp (mem_coe.mp hS)
    have ⟨hST, hSR⟩ := mem_powersetCard.mp hsize
    apply mem_coe.mpr
    have hsplit := card_inter_add_card_sdiff S A
    exact mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right, hSA⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A hST, by
          change (S \ A).card = R - j
          omega⟩⟩
  · intro p hp
    have ⟨hX, hY⟩ := mem_product.mp (mem_coe.mp hp)
    have ⟨hXA, hXj⟩ := mem_powersetCard.mp hX
    have ⟨hYTA, hYj⟩ := mem_powersetCard.mp hY
    have ⟨hYT, hYA⟩ := subset_sdiff.mp hYTA
    apply mem_coe.mpr
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hXA.trans hAT) hYT, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint (disjoint_of_subset_left hXA hYA.symm), hXj, hYj]
      omega
    · have hsplit : (p.1 ∪ p.2) ∩ A = p.1 := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hXA, disjoint_iff_inter_eq_empty.mp hYA,
          union_empty]
      rw [hsplit, hXj]
  · intro S _
    exact (union_comm _ _).trans (sdiff_union_inter S A)
  · intro p hp
    have ⟨hX, hY⟩ := mem_product.mp (mem_coe.mp hp)
    have hXA := (mem_powersetCard.mp hX).1
    have hYA := (subset_sdiff.mp (mem_powersetCard.mp hY).1).2
    apply Prod.ext
    · change (p.1 ∪ p.2) ∩ A = p.1
      rw [union_inter_distrib_right, inter_eq_left.mpr hXA, disjoint_iff_inter_eq_empty.mp hYA,
        union_empty]
    · change (p.1 ∪ p.2) \ A = p.2
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hXA,
        sdiff_eq_self_of_disjoint hYA, empty_union]

theorem OMA.solution : type_of% @OMA.S_mo_138313.main := by
  classical
  intro R B n hn
  let w := min (R + B) (2 * n - 1)
  let A := range w
  let T := range (R + B)
  let good := (T.powersetCard R).filter (redFirst (R + B) n)
  change (good.card : ℚ) / (T.powersetCard R).card =
    ((∑ j ∈ Icc n (min w R), w.choose j * (R + B - w).choose (R - j) : ℕ) : ℚ) /
      (R + B).choose R
  have hAT : A ⊆ T := range_mono (min_le_left _ _)
  have hToIcc : ∀ S ∈ good, (S ∩ A).card ∈ Icc n (min w R) := by
    intro S hS
    have ⟨hsize, hred⟩ := mem_filter.mp hS
    refine mem_Icc.mpr ⟨(redFirst_iff_prefix _ _ hn _).mp hred, le_min ?_ ?_⟩
    · simpa [A] using card_le_card (inter_subset_right : S ∩ A ⊆ A)
    · simpa [(mem_powersetCard.mp hsize).2] using card_le_card (inter_subset_left : S ∩ A ⊆ S)
  have hgood : good.card =
      ∑ j ∈ Icc n (min w R), w.choose j * (R + B - w).choose (R - j) := by
    rw [card_eq_sum_card_fiberwise (f := fun S => (S ∩ A).card)
      (t := Icc n (min w R)) (fun S hS => hToIcc S hS)]
    apply sum_congr rfl
    intro j hj
    have ⟨hjn, hjupper⟩ := mem_Icc.mp hj
    have hfiber : good.filter (fun S => (S ∩ A).card = j) =
        (T.powersetCard R).filter (fun S => (S ∩ A).card = j) := by
      ext S
      simp only [good, mem_filter, redFirst_iff_prefix _ _ hn]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hjn⟩, h.2⟩⟩
    rw [hfiber]
    simpa [A, T] using card_prefix_fiber A T hAT R j (hjupper.trans (min_le_right _ _))
  rw [hgood, card_powersetCard, show T.card = R + B from card_range _]
