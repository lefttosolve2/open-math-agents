import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H1 := by
  intro S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 B hB L hL x hxS hxL
  obtain ⟨h4, c0, c1, c2, c3⟩ := hB L hL
  have hsub : (W0 ∪ W1 ∪ W2 ∪ W3).filter (· ∈ L) ⊆ S.filter (· ∈ L) :=
    filter_subset_filter _ (union_subset (union_subset (union_subset h0 h1) h2) h3)
  have hS4 : (S.filter (· ∈ L)).card = 4 := by
    have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext y; simp [and_comm]
    have h := h4.2; rwa [← hset, Set.ncard_coe_finset] at h
  have hU4 : ((W0 ∪ W1 ∪ W2 ∪ W3).filter (· ∈ L)).card = 4 := by
    simp only [filter_union]
    rw [card_union_of_disjoint (disjoint_left.mpr fun y h1 h2 => by
          have h1' := mem_union.mp h1; have h2' := (mem_filter.mp h2).1
          rcases h1' with h1'' | h1''
          · rcases mem_union.mp h1'' with h0' | h1'''
            · exact disjoint_left.mp d03 (mem_filter.mp h0').1 h2'
            · exact disjoint_left.mp d13 (mem_filter.mp h1''').1 h2'
          · exact disjoint_left.mp d23 (mem_filter.mp h1'').1 h2'),
        card_union_of_disjoint (disjoint_left.mpr fun y h1 h2 => by
          have h2' := (mem_filter.mp h2).1
          rcases mem_union.mp h1 with h0' | h1'
          · exact disjoint_left.mp d02 (mem_filter.mp h0').1 h2'
          · exact disjoint_left.mp d12 (mem_filter.mp h1').1 h2'),
        card_union_of_disjoint (d01.mono (filter_subset _ _) (filter_subset _ _)), c0, c1, c2, c3]
  have heq := eq_of_subset_of_card_le hsub (by rw [hS4, hU4])
  have hxmem : x ∈ (W0 ∪ W1 ∪ W2 ∪ W3).filter (· ∈ L) := heq ▸ mem_filter.mpr ⟨hxS, hxL⟩
  exact (mem_filter.mp hxmem).1
