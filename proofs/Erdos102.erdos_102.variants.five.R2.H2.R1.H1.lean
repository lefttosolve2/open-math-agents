import OMAReductions.R_Erdos102_erdos_102_variants_five_R2_H2_R1

open EuclideanGeometry Erdos102

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R2_H2_R1.H1 := by
  classical
  intro P
  let lines := (P ×ˢ P).image fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²)
  have cover : {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < pointsOn P L} ⊆
      (lines : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨hl, hc⟩
    have h : 1 < (P.filter (· ∈ L)).card := lt_trans (by decide : 1 < 3) hc
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
    obtain ⟨hxP, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyP, hyL⟩ := Finset.mem_filter.mp hy
    have col : Collinear ℝ (L : Set ℝ²) := by
      rw [collinear_iff_finrank_le_one, ← L.direction_eq_vectorSpan]
      exact le_of_eq hl
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxP, hyP⟩, ?_⟩
    exact (col.affineSpan_eq_of_ne hxL hyL hxy).trans L.affineSpan_coe
  unfold richLineCount
  apply (Set.ncard_le_ncard cover lines.finite_toSet).trans
  rw [Set.ncard_coe_finset, sq, ← Finset.card_product]
  exact Finset.card_image_le
