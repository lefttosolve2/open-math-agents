import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3
open EuclideanGeometry Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3.H1 := by
  intro T B L4 hL4
  rw [← Finset.card_product B T]
  apply Finset.card_le_card_of_surjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2])
  intro L hL
  obtain ⟨hL_mem, a, ha, onL⟩ := Finset.mem_filter.mp hL
  have hL' := hL4 L hL_mem
  dsimp only [linesWithPointsFor] at hL'
  rcases hL'.1 with ⟨p, hp, q, hq, pq, rfl⟩
  obtain ⟨x, hx, ne, hline⟩ : ∃ x ∈ T, a ≠ x ∧ x ∈ line[ℝ, p, q] := by
    by_cases ap : a = p
    · exact ⟨q, hq, ap ▸ pq, right_mem_affineSpan_pair ..⟩
    · exact ⟨p, hp, ap, left_mem_affineSpan_pair ..⟩
  exact ⟨(a, x), Finset.mem_product.mpr ⟨ha, hx⟩,
    affineSpan_pair_eq_of_mem_of_mem_of_ne onL hline ne⟩
