import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1

-- Problem: Erdos101.erdos_101.R1.H1.R3.H2.R1.H1
-- Credit: @mijuny

namespace Aux_46111

open EuclideanGeometry
open scoped Classical

private lemma vertical_collinear (q : ℝ²) (s : Set ℝ²) (hs : ∀ p ∈ s, p 0 = q 0) :
    Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨q, EuclideanSpace.single 1 1, fun p hp => ⟨p 1 - q 1, ?_⟩⟩
  ext i
  fin_cases i
  · simp [hs p hp]
  · simp

private lemma vertical_filter_card_le_three {S W : Finset ℝ²}
    (hWS : W ⊆ S) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    {q : ℝ²} (hqS : q ∈ S) (hqW : q ∉ W) :
    (W.filter (fun p => p 0 = q 0)).card ≤ 3 := by
  let F := W.filter (fun p => p 0 = q 0)
  have hqF : q ∉ F := fun h => hqW (Finset.mem_filter.mp h).1
  let G := insert q F
  have hGS : G ⊆ S := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · exact hqS
    · exact hWS (Finset.mem_filter.mp hpF).1
  have hGcol : Collinear ℝ (G : Set ℝ²) := by
    apply vertical_collinear q (G : Set ℝ²)
    intro p hp
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpF
    · rfl
    · exact (Finset.mem_filter.mp hpF).2
  have hGle4 : G.card ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ G.card := by omega
    obtain ⟨T, hTG, hTcard⟩ := Finset.exists_subset_card_eq hge5
    have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := Finset.coe_subset.mpr (hTG.trans hGS)
    have hTcol : Collinear ℝ (T : Set ℝ²) := hGcol.subset (Finset.coe_subset.mpr hTG)
    have hTncard : (T : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hTcard]
    exact hcap (T : Set ℝ²) hTS (Finset.finite_toSet T) hTncard hTcol
  have hGcard : G.card = F.card + 1 := Finset.card_insert_of_notMem hqF
  change F.card ≤ 3
  omega

end Aux_46111

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1.H1 := by
  intro S W hWS hcap q1 q2 q3 hq1 hq2 hq3 _hnc hWprop
  have hq1W : q1 ∉ W := fun h => (hWprop q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have hq2W : q2 ∉ W := fun h => (hWprop q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have hq3W : q3 ∉ W := fun h => (hWprop q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have h1 := Aux_46111.vertical_filter_card_le_three hWS hcap hq1 hq1W
  have h2 := Aux_46111.vertical_filter_card_le_three hWS hcap hq2 hq2W
  have h3 := Aux_46111.vertical_filter_card_le_three hWS hcap hq3 hq3W
  have hsub : W.filter (fun p => p 0 = q1 0 ∨ p 0 = q2 0 ∨ p 0 = q3 0) ⊆
      W.filter (fun p => p 0 = q1 0) ∪
      (W.filter (fun p => p 0 = q2 0) ∪ W.filter (fun p => p 0 = q3 0)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp.2 with h | h | h
    · exact Or.inl ⟨hp.1, h⟩
    · exact Or.inr (Or.inl ⟨hp.1, h⟩)
    · exact Or.inr (Or.inr ⟨hp.1, h⟩)
  calc (W.filter (fun p => p 0 = q1 0 ∨ p 0 = q2 0 ∨ p 0 = q3 0)).card
      ≤ (W.filter (fun p => p 0 = q1 0) ∪
          (W.filter (fun p => p 0 = q2 0) ∪ W.filter (fun p => p 0 = q3 0))).card :=
        Finset.card_le_card hsub
    _ ≤ (W.filter (fun p => p 0 = q1 0)).card +
          ((W.filter (fun p => p 0 = q2 0)).card + (W.filter (fun p => p 0 = q3 0)).card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ 9 := by omega
