import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

/-! Two distinct pinned endpoints exhaust two of the four points allowed on a line.
The four-point cap is adapted from the merged proof of Erdos101.R1.H2.R1.H1.R2.H2.R1.H2. -/

open EuclideanGeometry Finset
open scoped Classical

private theorem line_card_le_four (S : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨U, hUs, hUn⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hNC (U : Set ℝ²) (Finset.coe_subset.mpr (hUs.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by rw [Set.ncard_coe_finset]; exact hUn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hUs hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro S hS z hz
  let F := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2])
  change F.card ≤ 2 * S.card
  apply card_le_mul_card_image_of_maps_to (s := F) (f := Prod.fst)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
  intro a ha
  by_cases hza : z = a
  · subst a
    apply le_trans (b := 0) _ (by decide)
    simp only [nonpos_iff_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact (mem_filter.mp h).2.2.1 he.symm
  let L := S.filter (fun p => p ∈ line[ℝ,z,a])
  have hzL : z ∈ L := mem_filter.mpr ⟨hz, left_mem_affineSpan_pair ..⟩
  have haL : a ∈ L.erase z := mem_erase.mpr ⟨Ne.symm hza, mem_filter.mpr ⟨ha, right_mem_affineSpan_pair ..⟩⟩
  apply le_trans (b := ((L.erase z).erase a).card)
  · apply card_le_card_of_injOn (fun p => p.2)
    · rintro ⟨x,y⟩ hp
      change (x,y) ∈ F.filter (fun v => v.1 = a) at hp
      obtain ⟨hF,he⟩ := mem_filter.mp hp
      change x = a at he
      subst a
      have hmem := (mem_filter.mp hF).1
      have hrel := (mem_filter.mp hF).2
      change x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ,x,y] at hrel
      obtain ⟨hxy,hzx,hzy,hline⟩ := hrel
      have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne hline (left_mem_affineSpan_pair ℝ x y) hzx
      exact mem_erase.mpr ⟨hxy.symm, mem_erase.mpr ⟨hzy.symm, mem_filter.mpr
        ⟨(mem_product.mp hmem).2, hl ▸ right_mem_affineSpan_pair ℝ x y⟩⟩⟩
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · rw [card_erase_of_mem haL, card_erase_of_mem hzL]
    have h := line_card_le_four S hS z a
    change L.card ≤ 4 at h
    omega
