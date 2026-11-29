import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1
-- Credit: @rossallandahl
-- H2 := ∀ X : Finset ℝ², (linesWithPointsFor 4 (X : Set ℝ²)).ncard ≤ X.card ^ 2

open EuclideanGeometry

-- Every four-point line is spanned by an ordered pair of points of X, and there are X.card ^ 2 pairs.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H2 := by
  classical
  intro X
  have hsub : linesWithPointsFor 4 (X : Set ℝ²) ⊆
      (((X ×ˢ X).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) :
        Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨a, ha, b, hb, -, rfl⟩, -⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, rfl⟩
  calc (linesWithPointsFor 4 (X : Set ℝ²)).ncard
      ≤ (((X ×ˢ X).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2}) :
        Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((X ×ˢ X).image (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).card :=
        Set.ncard_coe_finset _
    _ ≤ (X ×ˢ X).card := Finset.card_image_le
    _ = X.card ^ 2 := by rw [Finset.card_product, sq]
