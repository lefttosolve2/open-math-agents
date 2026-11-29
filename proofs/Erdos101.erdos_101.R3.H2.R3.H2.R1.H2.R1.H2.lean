import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1
-- Credit: @trnorga

open EuclideanGeometry
open scoped Classical

lemma OMA.diag_mem {x y w : ℝ²} (hxy : x ≠ y) (h : x 0 - x 1 = y 0 - y 1)
    (hw : w 0 - w 1 = x 0 - x 1) : w ∈ line[ℝ, x, y] := by
  have h0 : y 0 - x 0 ≠ 0 := by
    intro h0; apply hxy; ext i; fin_cases i <;> simp <;> linarith
  convert AffineMap.lineMap_mem_affineSpan_pair ((w 0 - x 0) / (y 0 - x 0)) x y
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> first | linarith | linear_combination (y 0 - x 0) * hw + (w 0 - x 0) * h | linear_combination (x 0 - y 0) * hw + (w 0 - x 0) * h | linear_combination (y 0 - x 0) * hw - (w 0 - x 0) * h | linear_combination (x 0 - y 0) * hw - (w 0 - x 0) * h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro T
  let D : ℝ² → Finset ℝ² := fun x => T.filter (fun w => w 0 - w 1 = x 0 - x 1)
  have key : ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 - x 1 = y 0 - y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))) ⊆ (T ×ˢ T).biUnion (fun p =>
      if (D p.1).card ≤ 4 then (D p.1).image (fun y => ({p.1, y, p.2} : Finset ℝ²)) else ∅) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsT, hs3⟩, x, hx, y, hy, hxy, hd, hL⟩ := hs
    obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ s, z ≠ x ∧ z ≠ y := by
      by_contra! H
      have : s ⊆ {x, y} := fun w hw =>
        Finset.mem_insert.2 ((eq_or_ne w x).imp id (fun h => Finset.mem_singleton.2 (H w hw h)))
      have := (Finset.card_le_card this).trans Finset.card_le_two
      omega
    have hseq : ({x, y, z} : Finset ℝ²) = s :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, *])
        (by rw [hs3, Finset.card_eq_three.2 ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩])
    have hD : (D x).card ≤ 4 := by
      obtain ⟨_, hc⟩ := hL
      rw [← hc, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)
      simp only [D, Finset.coe_filter, Set.mem_ofPred_eq] at hw
      exact ⟨OMA.diag_mem hxy hd hw.2, hw.1⟩
    simp only [Finset.mem_biUnion, Finset.mem_product]
    refine ⟨(x, z), ⟨hsT hx, hsT hz⟩, ?_⟩
    rw [if_pos hD]
    exact Finset.mem_image.2 ⟨y, by simp [D, hsT hy, hd], hseq⟩
  calc _ ≤ _ := Finset.card_le_card key
    _ ≤ (T ×ˢ T).card * 4 := Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => by
        split_ifs with h
        · exact Finset.card_image_le.trans h
        · simp)
    _ = 4 * T.card ^ 2 := by rw [Finset.card_product]; ring
