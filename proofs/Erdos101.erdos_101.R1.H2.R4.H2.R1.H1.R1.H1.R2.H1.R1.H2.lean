import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2_H1_R1

-- Credit: @NathanNT
open EuclideanGeometry

-- Two products suffice. The pair (p₂,p₁) determines the same line as
-- (p₀,p₁) because both are distinct pairs on that line.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  intro n U₀ U₁ U₂ h₀ h₁ _ B hB U hU
  let join : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, p.1, p.2]
  have count (V : Finset ℝ²) (h : B ⊆ (V ×ˢ U₁).image join) :
      B.card ≤ V.card * U₁.card := by
    simpa only [Finset.card_product] using
      (Finset.card_le_card h).trans Finset.card_image_le
  have b₀ : B.card ≤ U₀.card * U₁.card := by
    apply count
    intro L hL
    obtain ⟨x, hx, y, hy, z, _, _, _, _, rfl, _⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have b₂ : B.card ≤ U₂.card * U₁.card := by
    apply count
    intro L hL
    obtain ⟨x, _, y, hy, z, hz, _, _, hyz, rfl, hm⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(z, y), Finset.mem_product.mpr ⟨hz, hy⟩,
      affineSpan_pair_eq_of_left_mem_of_ne hm hyz.symm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl
  · exact b₀.trans (Nat.mul_le_mul_left _ h₁)
  · rw [Nat.mul_comm]
    exact b₀.trans (Nat.mul_le_mul_right _ h₀)
  · exact b₂.trans (Nat.mul_le_mul_left _ h₁)
