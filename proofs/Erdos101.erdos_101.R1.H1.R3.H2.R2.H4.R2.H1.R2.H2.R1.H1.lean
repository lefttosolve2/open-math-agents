import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R2_H2_R1.H1 := by
  intro S W q hWS hq hqW _ hlines a ha
  have hL := (hlines a ha).2
  set L := line[ℝ, q, a]
  have hsub : ((insert q (W.filter (fun b => L = line[ℝ, q, b])) : Finset ℝ²) : Set ℝ²) ⊆
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    intro x hx
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · exact ⟨left_mem_affineSpan_pair ℝ _ _, hq⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      refine ⟨?_, hWS hx.1⟩
      rw [hx.2]
      exact right_mem_affineSpan_pair ℝ _ _
  have hfin : ((L : Set ℝ²) ∩ (S : Set ℝ²)).Finite :=
    S.finite_toSet.subset Set.inter_subset_right
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hL, Finset.card_insert_of_notMem] at h1
  · omega
  · intro hm
    exact hqW (Finset.mem_filter.mp hm).1
