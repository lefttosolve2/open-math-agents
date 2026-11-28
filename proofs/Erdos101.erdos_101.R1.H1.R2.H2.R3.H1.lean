import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H1 := by
  classical
  intro S W0 W1 W2 W3 hW0 hW1 hW2 hW3 d01 d02 d03 d12 d13 d23 B hB L hL x hxS hxL
  have hS4 : (S.filter (fun p => p ∈ L)).card = 4 := by
    have hnc := (hB L hL).1.2
    have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set _) := by
      ext y
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hnc
  let U := W0 ∪ W1 ∪ W2 ∪ W3
  have hUS : U ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hW0 hW1) hW2) hW3
  let F0 := W0.filter (fun p => p ∈ L)
  let F1 := W1.filter (fun p => p ∈ L)
  let F2 := W2.filter (fun p => p ∈ L)
  let F3 := W3.filter (fun p => p ∈ L)
  have hf_eq : U.filter (fun p => p ∈ L) = F0 ∪ F1 ∪ F2 ∪ F3 := by
    simp only [U, F0, F1, F2, F3, Finset.filter_union]
  have hd01' : Disjoint F0 F1 := d01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd02' : Disjoint F0 F2 := d02.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd03' : Disjoint F0 F3 := d03.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd12' : Disjoint F1 F2 := d12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd13' : Disjoint F1 F3 := d13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd23' : Disjoint F2 F3 := d23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hU_card : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hf_eq,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd03', hd13'⟩, hd23'⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02', hd12'⟩),
      Finset.card_union_of_disjoint hd01',
      (hB L hL).2.1, (hB L hL).2.2.1, (hB L hL).2.2.2.1, (hB L hL).2.2.2.2]
  have hsub : U.filter (fun p => p ∈ L) ⊆ S.filter (fun p => p ∈ L) :=
    Finset.filter_subset_filter _ hUS
  have heq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hU_card, hS4])
  have hx_mem : x ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hxS, hxL⟩
  rw [← heq] at hx_mem
  exact (Finset.mem_filter.mp hx_mem).1
