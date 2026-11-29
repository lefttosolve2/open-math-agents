import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1
-- Idea: q1, q2, q3 are not in W, and the horizontal line through each qi holds at most 4 points
-- of S (no 5 collinear), so at most 3 points of W share the second coordinate of qi.

open EuclideanGeometry

lemma OMA_aux_horiz_collinear (s : Set ℝ²) (q : ℝ²) (hq : q ∈ s)
    (h : ∀ p ∈ s, p 1 = q 1) : Collinear ℝ s := by
  rw [collinear_iff_of_mem hq]
  refine ⟨EuclideanSpace.single 0 1, fun p hp => ⟨p 0 - q 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [h p hp]

lemma OMA_aux_horiz_card (S W : Finset ℝ²) (hW : W ⊆ S) (h5 : NonCollinearFor 5 (S : Set ℝ²))
    (q : ℝ²) (hqS : q ∈ S) (hqW : q ∉ W) :
    (W.filter (fun p => p 1 = q 1)).card ≤ 3 := by
  classical
  by_contra hc
  rw [not_le] at hc
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (W.filter (fun p => p 1 = q 1)).card by omega)
  have hqT : q ∉ T := fun h => hqW (Finset.mem_filter.mp (hT h)).1
  apply h5 ((insert q T : Finset ℝ²) : Set ℝ²)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hqS
    · exact hW (Finset.mem_filter.mp (hT hx)).1
  · exact Finset.finite_toSet _
  · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hqT, hTc]
  · apply OMA_aux_horiz_collinear _ q (by simp)
    intro p hp
    rw [Finset.mem_coe, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · rfl
    · exact (Finset.mem_filter.mp (hT hp)).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro S W hWS h5 q1 q2 q3 h1 h2 h3 _ hp
  classical
  have n1 : q1 ∉ W := fun h => (hp q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have n2 : q2 ∉ W := fun h => (hp q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have n3 : q3 ∉ W := fun h => (hp q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have c1 := OMA_aux_horiz_card S W hWS h5 q1 h1 n1
  have c2 := OMA_aux_horiz_card S W hWS h5 q2 h2 n2
  have c3 := OMA_aux_horiz_card S W hWS h5 q3 h3 n3
  have hsub : (W.filter (fun p => p 1 = q1 1 ∨ p 1 = q2 1 ∨ p 1 = q3 1)) ⊆
      (W.filter (fun p => p 1 = q1 1) ∪ W.filter (fun p => p 1 = q2 1)) ∪
        W.filter (fun p => p 1 = q3 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    tauto
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 9 := by omega
