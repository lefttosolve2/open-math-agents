import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H2

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2.H2
  intro T B hNC U hline hcov
  constructor
  · have hsub : U ⊆ ((B ×ˢ B).filter (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2)).biUnion
        (fun ab => U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])) := by
      intro p hp
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, -, -, -, -, -, -, hpab, -⟩ := hcov p hp
      exact Finset.mem_biUnion.mpr ⟨(a, b),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
        Finset.mem_filter.mpr ⟨hp, hpab⟩⟩
    calc U.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ (B ×ˢ B).filter (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2),
            (U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ (B ×ˢ B).filter (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2), 2 := by
          apply Finset.sum_le_sum
          intro ab hab
          obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hab
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
          exact hline ab.1 ha ab.2 hb hne
      _ = ((B ×ˢ B).filter (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2)).card * 2 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (B ×ˢ B).card * 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 2 * B.card ^ 2 := by rw [Finset.card_product]; ring
  · exact NonCollinearFor.subset (Finset.coe_subset.mpr Finset.sdiff_subset) hNC

end ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2.H2 := ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H2.leaf
